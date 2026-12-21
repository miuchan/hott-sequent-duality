import CubicalSignatureNativeResolutionLocalization
import CubicalSignatureNativePrefixFillerEvaluationComparisons

namespace NatCubical.Glue.Sections.SignatureNativeLocalizedFillerEvaluation

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pathMorphism)
open SignatureNativePrefixSharedResolutions (Resolution)
open SignatureNativePrefixFillerArities
  (fillers argument upper reversedFill reverse upper_over reversedFill_false reversedFill_true reversedFill_base)
open SignatureNativePrefixFillerMotiveBaseChange (selected selected_argument)
open SignatureNativeResolutionLocalization (Roof Uniform shapes localized includeMaps)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open GuardedCarrierReflection

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

/-- At an actual model, plain evaluations have their original carrier
homotopy classes. Each uniform arity projection already has a natural inverse. -/
def evaluate (X : C.Obj) : Functor (shapes P) Carrier.category where
  obj S := S.space X
  map map := Carrier.graph (map.map X)
  map_id _ := rfl
  map_comp _ _ := rfl

def evaluateInverts (X : C.Obj) {S T : Shape P} (map : Morphism S T) (uniform : Uniform map) :
    Inverse ((evaluate X).map map) :=
  Carrier.inverseOfUniform (map.map X) (Classical.choice (uniform X))

def evaluateLocalized (X : C.Obj) : Functor (localized P) Carrier.category :=
  Localization.descend (D := shapes P) Uniform (evaluate X) (evaluateInverts X)

theorem evaluate_roof {S T : Shape P} (roof : Roof S T) (X : C.Obj) :
    (evaluateLocalized X).map roof.localizedMap = roof.interpretation (evaluate X) (evaluateInverts X) := by
  rfl

/-- A chosen section represents the exact read of the same strict roof.
The section may be the actual kernel choice in this model alone. -/
theorem evaluate_section {S T : Shape P} (roof : Roof S T) (X : C.Obj)
    (sectionMap : Map (S.space X) (roof.resolution.arity.space X))
    (splits : sectionMap.thenMap (roof.resolution.toArgument.map X) = Map.identityMap (S.space X)) :
    (evaluateLocalized X).map roof.localizedMap = Carrier.graph (sectionMap.thenMap (roof.read.map X)) := by
  let inverse := evaluateInverts X roof.resolution.toArgument (fun Y => ⟨roof.resolution.uniform Y⟩)
  have sectionClass : inverse.inv = Carrier.graph sectionMap :=
    Inverse.cancel_right inverse (inverse.inv_forward.trans (congrArg Carrier.graph splits).symm)
  exact (evaluate_roof roof X).trans (congrArg (fun map => Carrier.thenDo map (Carrier.graph (roof.read.map X))) sectionClass)

section Transport

variable {S T R U : Shape P} (source : Roof S T) (target : Roof R U) {X Y : C.Obj}
  (input : Map (S.space X) (R.space Y)) (output : Map (T.space X) (U.space Y))
  (apex : Map (source.resolution.arity.space X) (target.resolution.arity.space Y))
  (base : (source.resolution.toArgument.map X).thenMap input =
    apex.thenMap (target.resolution.toArgument.map Y))
  (read : (source.read.map X).thenMap output = apex.thenMap (target.read.map Y))

include base read in
/-- The two strict squares of a roof survive its interpretation. This also
applies when the target roof consists of complete model paths. -/
theorem transport :
    Carrier.thenDo ((evaluateLocalized X).map source.localizedMap) (Carrier.graph output) =
    Carrier.thenDo (Carrier.graph input) ((evaluateLocalized Y).map target.localizedMap) := by
  let D := Carrier.category
  let p := (evaluate X).map source.resolution.toArgument
  let q := (evaluate Y).map target.resolution.toArgument
  let f := Carrier.graph input
  let g := Carrier.graph output
  let lift := Carrier.graph apex
  let first := (evaluateLocalized X).map source.localizedMap
  let next := (evaluateLocalized Y).map target.localizedMap
  have firstRead : D.thenDo p first = Carrier.graph (source.read.map X) :=
    (congrArg (D.thenDo p) (evaluate_roof source X)).trans (Roof.after_argument (evaluate X) (evaluateInverts X) source)
  have nextRead : D.thenDo q next = Carrier.graph (target.read.map Y) :=
    (congrArg (D.thenDo q) (evaluate_roof target Y)).trans (Roof.after_argument (evaluate Y) (evaluateInverts Y) target)
  have sourceSquare : D.thenDo p (D.thenDo first g) = D.thenDo lift (Carrier.graph (target.read.map Y)) :=
    (D.assoc p first g).symm.trans ((congrArg (fun map => D.thenDo map g) firstRead).trans (congrArg Carrier.graph read))
  have targetSquare : D.thenDo p (D.thenDo f next) = D.thenDo lift (Carrier.graph (target.read.map Y)) :=
    (D.assoc p f next).symm.trans ((congrArg (fun map => D.thenDo map next) (congrArg Carrier.graph base)).trans
      ((D.assoc lift q next).trans (congrArg (D.thenDo lift) nextRead)))
  exact Inverse.cancel_left (evaluateInverts X source.resolution.toArgument (fun Z => ⟨source.resolution.uniform Z⟩))
    (sourceSquare.trans targetSquare.symm)

theorem arrow_reads {S T : Shape P} (roof : Roof S T) {X Y : C.Obj} (arrow : C.Hom X Y) :
    Carrier.thenDo ((evaluateLocalized X).map roof.localizedMap) (Carrier.graph (T.change arrow)) =
    Carrier.thenDo (Carrier.graph (S.change arrow)) ((evaluateLocalized Y).map roof.localizedMap) :=
  transport roof roof (S.change arrow) (T.change arrow) (roof.resolution.arity.change arrow)
    (roof.resolution.toArgument.natural arrow) (roof.read.natural arrow)

end Transport

section Fillers

variable {S V Q : Shape P} (over : Morphism V Q) (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))
  (kan : ∀ X, Kan Cofibrations.original (over.map X))

abbrev resolution := Resolution.ofFiller over cap trace starts kan

/-- The upper value is a morphism of the original arity in the localization. -/
def j : Roof S V := ⟨resolution over cap trace starts kan, upper over cap trace starts⟩

/-- For reflexivity, reversal carries the entire computation path. -/
def beta : Roof S (pathShape V) := ⟨resolution over cap trace starts kan, reversedFill over cap trace starts⟩

theorem j_over :
    (localized P).thenDo (j over cap trace starts kan).localizedMap ((includeMaps P).map over) =
      (includeMaps P).map (trace.thenMap (endpointMorphism Q true)) := by
  rw [Roof.localized_postcompose]
  exact Roof.localized_prescribed _ _ (upper_over over cap trace starts)

theorem beta_lower :
    (localized P).thenDo (beta over cap trace starts kan).localizedMap ((includeMaps P).map (endpointMorphism V false)) =
      (j over cap trace starts kan).localizedMap := by
  exact (Roof.localized_postcompose (beta over cap trace starts kan) (endpointMorphism V false)).trans
    (congrArg (fun read => (⟨resolution over cap trace starts kan, read⟩ : Roof S V).localizedMap)
      (reversedFill_false over cap trace starts))

theorem beta_upper :
    (localized P).thenDo (beta over cap trace starts kan).localizedMap ((includeMaps P).map (endpointMorphism V true)) =
      (includeMaps P).map cap := by
  exact (Roof.localized_postcompose (beta over cap trace starts kan) (endpointMorphism V true)).trans
    (Roof.localized_prescribed _ _ (reversedFill_true over cap trace starts))

theorem beta_over :
    (localized P).thenDo (beta over cap trace starts kan).localizedMap ((includeMaps P).map (pathMorphism over)) =
      (includeMaps P).map (trace.thenMap (reverse Q)) := by
  exact (Roof.localized_postcompose (beta over cap trace starts kan) (pathMorphism over)).trans
    (Roof.localized_prescribed _ _ (reversedFill_base over cap trace starts))

theorem evaluate_j (X : C.Obj) :
    (evaluateLocalized X).map (j over cap trace starts kan).localizedMap = Carrier.graph
      ((selected over cap trace starts X (kan X)).thenMap ((upper over cap trace starts).map X)) :=
  evaluate_section (j over cap trace starts kan) X _ (selected_argument over cap trace starts X (kan X))

theorem evaluate_beta (X : C.Obj) :
    (evaluateLocalized X).map (beta over cap trace starts kan).localizedMap = Carrier.graph
      ((selected over cap trace starts X (kan X)).thenMap ((reversedFill over cap trace starts).map X)) :=
  evaluate_section (beta over cap trace starts kan) X _ (selected_argument over cap trace starts X (kan X))

end Fillers

end
end NatCubical.Glue.Sections.SignatureNativeLocalizedFillerEvaluation
