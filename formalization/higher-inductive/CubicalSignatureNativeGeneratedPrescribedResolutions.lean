import CubicalSignatureNativePrescribedResolutions
import CubicalSignatureNativeGuardTableAnchor
import CubicalSignatureNativePrefixTableMaps
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativeGeneratedPrescribedResolutions

open BoundSides (CubeSub)
open DependentProduct (Section)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism external)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixArityLimits (product productLift pullback left right lift)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativeGuardTableAnchor (anchor slot probe)
open SignatureNativeGuardedCellFilling (faceContext pullFace)
open SignatureNativePrescribedResolutions (Prescribed)
open SignatureNativePrescribedResolutionFibres (Respects)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B K : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S : Shape P} {resolution : Resolution S} {parameter : Morphism S (external P K)}
  {face : CofibrantParameterFace Cofibrations.original K} (chosen : Prescribed resolution parameter face)

private abbrev parameterUp := resolution.toArgument.thenMap parameter
private abbrev currentGuard := guardShape resolution.arity (parameterUp (resolution := resolution) (parameter := parameter)) face
private abbrev earlierGuard := guardShape S parameter face

private theorem chosen_argument (X : C.Obj) {d : Nat}
    (point : ((earlierGuard (parameter := parameter) (face := face)).space X).At d) :
    (resolution.toArgument.map X).apply ((chosen.value.map X).apply point) = point.val :=
  congrArg (fun (arrow : Morphism (earlierGuard (parameter := parameter) (face := face)) S) =>
    (arrow.map X).apply point) chosen.over

/-- The prescribed value is evaluated at the same original external
    coordinate, so it is a member of the guard on the resolution itself. -/
def guardedValue : Morphism (earlierGuard (parameter := parameter) (face := face))
    (currentGuard (resolution := resolution) (parameter := parameter) (face := face)) where
  map X := ⟨fun point => ⟨(chosen.value.map X).apply point,
    (congrArg (fun value => face.Holds ((parameter.map X).apply value)) (chosen_argument chosen X point)).mpr point.property⟩,
    fun point sub => Subtype.ext ((chosen.value.map X).natural point sub)⟩
  natural f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun arrow => arrow.apply point) (chosen.value.natural f))
  preserves f := Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (fun arrow => arrow.apply point) (chosen.value.preserves f))

theorem guardedValue_slot :
    (guardedValue chosen).thenMap (slot (parameterUp (resolution := resolution) (parameter := parameter)) face) =
      slot parameter face :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    Subtype.ext (congrArg (parameter.map X).apply (chosen_argument chosen X point)))

abbrev guardTable := SignatureNativeGuardTableAnchor.table (parameterUp (resolution := resolution) (parameter := parameter)) face

/-- The table of the actual retained argument, at every guarded probe. -/
abbrev actualTable : Morphism resolution.arity (guardTable (resolution := resolution) (parameter := parameter) (face := face)) :=
  anchor (parameterUp (resolution := resolution) (parameter := parameter)) face

/-- The table of prescribed values at exactly the same guarded probes. -/
def prescribedTable : Morphism resolution.arity
    (guardTable (resolution := resolution) (parameter := parameter) (face := face)) :=
  (resolution.toArgument.thenMap (anchor parameter face)).thenMap
    (SignatureNativePrefixTableMaps.map (SignatureNativeGuardedCellFilling.inclusion face) (slot parameter face)
      (slot (parameterUp (resolution := resolution) (parameter := parameter)) face) (guardedValue chosen)
      (guardedValue_slot chosen))

private def pieces (_ : ULift.{u} Bool) : Shape P :=
  guardTable (resolution := resolution) (parameter := parameter) (face := face)

private def pair : Morphism resolution.arity (product (pieces (resolution := resolution) (parameter := parameter) (face := face))) :=
  productLift (pieces (resolution := resolution) (parameter := parameter) (face := face)) (fun ⟨sign⟩ =>
    if sign then prescribedTable chosen else actualTable)

private def diagonal : Morphism (guardTable (resolution := resolution) (parameter := parameter) (face := face))
    (product (pieces (resolution := resolution) (parameter := parameter) (face := face))) :=
  productLift (pieces (resolution := resolution) (parameter := parameter) (face := face)) (fun _ => Morphism.id _)

/-- Express the equality of the two whole tables as an existing literal
    compatible pullback along the ordinary table diagonal. -/
def representative : Shape P :=
  pullback (pair chosen) (diagonal (resolution := resolution) (parameter := parameter) (face := face))

def toResolution : Morphism (representative chosen) resolution.arity :=
  left (pair chosen) (diagonal (resolution := resolution) (parameter := parameter) (face := face))

/-- Only the retained unconstrained arity needs a generated derivation.
    The original parameter and prescribed assignment are typed morphisms. -/
def generated (body : Generated P resolution.arity) : Generated P (representative chosen) :=
  let table := Generated.table (SignatureNativeGuardedCellFilling.inclusion face)
    (slot (parameterUp (resolution := resolution) (parameter := parameter)) face)
    (.guard (parameterUp (resolution := resolution) (parameter := parameter)) face body)
  .compatible (pair chosen) (diagonal (resolution := resolution) (parameter := parameter) (face := face))
    body table (.products _ (fun _ => table))

private abbrev originalCondition (X : C.Obj) {d : Nat} (value : (resolution.arity.space X).At d) :=
  Respects (resolution.toArgument.map X) (pullFace face (parameter.map X)) (chosen.value.map X) value

private theorem parameterAt (X : C.Obj) {d e : Nat} (value : (resolution.arity.space X).At d) (sub : CubeSub d e) :
    (parameter.map X).apply ((resolution.toArgument.map X).apply ((resolution.arity.space X).restrict value sub)) =
      K.restrict ((parameter.map X).apply ((resolution.toArgument.map X).apply value)) sub :=
  (((parameterUp (resolution := resolution) (parameter := parameter)).map X).natural value sub).symm

/-- Equality of the two actual tables means exactly that every original
    active guard probe reads the prescribed value. -/
theorem equal_tables_iff (X : C.Obj) {d : Nat} (value : (resolution.arity.space X).At d) :
    (actualTable.map X).apply value = ((prescribedTable chosen).map X).apply value ↔ originalCondition chosen X value := by
  constructor
  · intro same e sub visible
    let position : (faceContext face).At e :=
      ⟨(parameter.map X).apply ((resolution.toArgument.map X).apply ((resolution.arity.space X).restrict value sub)), visible⟩
    let named := parameterAt (resolution := resolution) (parameter := parameter) X value sub
    have sameValues : ((actualTable.map X).apply value).2 = ((prescribedTable chosen).map X |>.apply value).2 :=
      eq_of_heq (Sigma.ext_iff.mp same).2
    have compared := congrArg (fun t => t.apply sub position named) sameValues
    refine (congrArg Subtype.val compared).trans ?_
    exact congrArg (chosen.value.map X).apply
      (Subtype.ext ((resolution.toArgument.map X).natural value sub))
  · intro respects
    refine Sigma.ext rfl (heq_of_eq (Section.ext ?_))
    intro e sub position named
    let localPoint := probe (parameterUp (resolution := resolution) (parameter := parameter)) face X value sub position named
    let old := probe parameter face X ((resolution.toArgument.map X).apply value) sub position named
    apply Subtype.ext
    exact (respects sub localPoint.property).trans
      (congrArg (chosen.value.map X).apply
        (Subtype.ext ((resolution.toArgument.map X).natural value sub).symm))

private theorem paired_match (X : C.Obj) :
    (chosen.inclusion.map X).thenMap ((pair chosen).map X) =
      ((chosen.inclusion.thenMap actualTable).map X).thenMap
        ((diagonal (resolution := resolution) (parameter := parameter) (face := face)).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  funext side
  rcases side with ⟨sign⟩
  cases sign
  · rfl
  · exact ((equal_tables_iff chosen X point.val).mpr point.property).symm

/-- A canonically prescribed cube names the common table by its original
    retained guard observations. -/
def forward : Morphism chosen.arity (representative chosen) :=
  lift (pair chosen) (diagonal (resolution := resolution) (parameter := parameter) (face := face))
    chosen.inclusion (chosen.inclusion.thenMap actualTable) (paired_match chosen)

private theorem storedFirst (X : C.Obj) {d : Nat} (point : ((representative chosen).space X).At d) :
    point.val.2 = (actualTable.map X).apply point.val.1 :=
  congrArg (fun table => table ⟨false⟩) point.property

private theorem storedSecond (X : C.Obj) {d : Nat} (point : ((representative chosen).space X).At d) :
    point.val.2 = ((prescribedTable chosen).map X).apply point.val.1 :=
  congrArg (fun table => table ⟨true⟩) point.property

/-- The table equality enforces the original predicate at every probe,
    so the original retained cube belongs to the prescribed refinement. -/
def backward : Morphism (representative chosen) chosen.arity where
  map X := ⟨fun point => ⟨point.val.1,
    (equal_tables_iff chosen X point.val.1).mp
      ((storedFirst chosen X point).symm.trans (storedSecond chosen X point))⟩,
      fun point sub => Subtype.ext (((toResolution chosen).map X).natural point sub)⟩
  natural f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun arrow => arrow.apply point) ((toResolution chosen).natural f))
  preserves f := Map.equal_of_apply_eq fun point => Subtype.ext
    (congrArg (fun arrow => arrow.apply point) ((toResolution chosen).preserves f))

theorem forward_over : (forward chosen).thenMap (toResolution chosen) = chosen.inclusion :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem backward_over : (backward chosen).thenMap chosen.inclusion = toResolution chosen :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => rfl)

theorem forward_backward : (forward chosen).thenMap (backward chosen) = Morphism.id chosen.arity :=
  Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun _ => Subtype.ext rfl)

theorem backward_forward : (backward chosen).thenMap (forward chosen) = Morphism.id (representative chosen) :=
  Morphism.ext (funext fun X => Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (storedFirst chosen X point).symm))

/-- Read the prescribed value on every original guarded probe of the
    generated representative, including mixed substitutions. -/
theorem probe_reads (X : C.Obj) {d e : Nat} (point : ((representative chosen).space X).At d)
    (sub : CubeSub d e)
    (active : face.Holds ((parameter.map X).apply ((resolution.toArgument.map X).apply
      ((resolution.arity.space X).restrict (((toResolution chosen).map X).apply point) sub)))) :
    (resolution.arity.space X).restrict (((toResolution chosen).map X).apply point) sub =
      (chosen.value.map X).apply ⟨(resolution.toArgument.map X).apply
        ((resolution.arity.space X).restrict (((toResolution chosen).map X).apply point) sub), active⟩ :=
  (((backward chosen).map X).apply point).property sub active

/-- Use the existing marked prescribed refinement on its generated
    representative, with the original unconstrained argument. -/
def refined : Resolution S where
  arity := representative chosen
  toArgument := (toResolution chosen).thenMap resolution.toArgument
  uniform X := UniformFillers.retract (larger := chosen.refine.toArgument.map X) {
    intoDomain := (backward chosen).map X
    backDomain := (forward chosen).map X
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare := fun _ => rfl
    backSquare := fun _ => rfl
    domainCancel := fun point =>
      congrArg (fun arrow => (arrow.map X).apply point) (backward_forward chosen)
    baseCancel := fun _ => rfl } (chosen.refine.uniform X)

theorem forward_argument : (forward chosen).thenMap (refined chosen).toArgument = chosen.refine.toArgument :=
  congrArg (fun arrow => arrow.thenMap resolution.toArgument) (forward_over chosen)

theorem backward_argument : (backward chosen).thenMap chosen.refine.toArgument = (refined chosen).toArgument :=
  congrArg (fun arrow => arrow.thenMap resolution.toArgument) (backward_over chosen)

/-- At the root of an active guard the generated resolution agrees
    strictly with the original prescribed map. -/
theorem reads_at (X : C.Obj) {d : Nat} (point : ((representative chosen).space X).At d)
    (active : face.Holds ((parameter.map X).apply (((refined chosen).toArgument.map X).apply point))) :
    ((toResolution chosen).map X).apply point =
      (chosen.value.map X).apply ⟨((refined chosen).toArgument.map X).apply point, active⟩ :=
  chosen.reads (((backward chosen).map X).apply point) active

/-- Pin the actual prespecified choice in the generated representative. -/
def pinned : Morphism (earlierGuard (parameter := parameter) (face := face)) (representative chosen) :=
  chosen.pinned.thenMap (forward chosen)

theorem pinned_reads : (pinned chosen).thenMap (toResolution chosen) = chosen.value :=
  (congrArg chosen.pinned.thenMap (forward_over chosen)).trans chosen.pinned_reads

theorem pinned_over : (pinned chosen).thenMap (refined chosen).toArgument = guardInclusion S parameter face :=
  (congrArg (fun arrow => arrow.thenMap resolution.toArgument) (pinned_reads chosen)).trans chosen.over

end
end NatCubical.Glue.Sections.SignatureNativeGeneratedPrescribedResolutions
