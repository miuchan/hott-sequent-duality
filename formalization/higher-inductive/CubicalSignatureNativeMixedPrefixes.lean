import CubicalSignatureNativePrefixUniverseTerminal
import CubicalSignatureNativePrefixUniverseMatchingComposition
import CubicalSignatureNativePrefixUniversePathMarking
import CubicalSignatureNativePrefixUniversePullbacks
import CubicalSignatureNativePrefixUniverseShapes
import CubicalSignatureNativePrefixExactExpressions

namespace NatCubical.Glue.Sections.SignatureNativeMixedPrefixes

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixMatchingLimits (Terminal Selected)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixExactExpressions (Generated)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedPrefixPaths (Evaluation extendPaths)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback nativeCarrier)
open SignatureNativeDependentFibrations (Chosen)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor Inverse)
open OperationalHypercovers (Pullback HypercoverSystem)
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{u+1,u+1}}

/-- A chosen cone retains the actual native pullback in both old sorts. -/
structure Cone (carrier : Functor C (SignatureNativeDependentSorts.category B))
    {X Y Z : C.Obj} (a : C.Hom X Z) (b : C.Hom Y Z) where
  cone : Pullback a b
  atIndex : TotalPullback (carrier.map a).index.value (carrier.map b).index.value
    (carrier.map cone.left).index.value (carrier.map cone.right).index.value
  atTotal : TotalPullback (carrier.map a).total.value (carrier.map b).total.value
    (carrier.map cone.left).total.value (carrier.map cone.right).total.value

/-- A mixed prefix retains every previous relative matching test, in
    addition to the original two native carrier tests. -/
structure Prefix (B : Context.{u}) where
  models : SortCategory.{u+1,u+1}
  carrier : Functor models (SignatureNativeDependentSorts.category B)
  paths : Paths carrier
  Fibration : ∀ {X Y : models.Obj}, models.Hom X Y → Type (u+1)
  Marked : ∀ {X Y : models.Obj}, models.Hom X Y → Prop
  coreMarked : ∀ {X Y : models.Obj} {f : models.Hom X Y}, Marked f → SignatureNativeDependentSorts.Marked (carrier.map f)
  coreFib : ∀ {X Y : models.Obj} {f : models.Hom X Y}, Fibration f → Chosen (carrier.map f)
  identityMarked : ∀ X, Marked (models.id X)
  composeFib : ∀ {X Y Z} {a : models.Hom X Y} {b : models.Hom Y Z},
    Fibration a → Fibration b → Fibration (models.thenDo a b)
  composeMarked : ∀ {X Y Z} {a : models.Hom X Y} {b : models.Hom Y Z},
    Marked a → Marked b → Marked (models.thenDo a b)
  isoMarked : ∀ {X Y} {f : models.Hom X Y}, Inverse (E := models) f → Marked f
  markedFib : ∀ {X Y : models.Obj} {f : models.Hom X Y}, Marked f → Fibration f
  terminal : Terminal carrier
  terminalFib : ∀ X, Fibration (terminal.arrow X)
  pullback : ∀ {X Y Z : models.Obj} (a : models.Hom X Z) (b : models.Hom Y Z), Fibration b →
    Σ chosen : Cone carrier a b, Fibration chosen.cone.left
  markedPullback : ∀ {X Y Z : models.Obj} (a : models.Hom X Z) (b : models.Hom Y Z), Marked b →
    {chosen : Cone carrier a b // Marked chosen.cone.left}
  rightFib : ∀ {X Y : models.Obj} (f : models.Hom X Y), Fibration (paths f).right
  leftMarked : ∀ {X Y : models.Obj} (f : models.Hom X Y), Marked (paths f).left

namespace Prefix

def native (B : Context.{u}) : Prefix B where
  models := SignatureNativeDependentSorts.category B
  carrier := nativeCarrier B
  paths := SignatureNativePrefixPaths.native B
  Fibration f := Chosen f
  Marked f := SignatureNativeDependentSorts.Marked f
  coreMarked h := h
  coreFib h := h
  identityMarked := SignatureNativeDependentSorts.Marked.identity
  composeFib a b := a.thenMap b
  composeMarked {_ _ _} {_ _} a b := SignatureNativeDependentSorts.Marked.thenMap _ _ a b
  isoMarked := SignatureNativeDependentSorts.Marked.ofInverse
  markedFib h := Chosen.ofMarked h
  terminal := (SignatureNativePrefixMatchingLimits.native B).terminal
  terminalFib := (SignatureNativePrefixMatchingLimits.native B).terminal.fibration
  pullback a b chosen :=
    let pb := (SignatureNativePrefixMatchingLimits.native B).pullback a b chosen
    ⟨⟨pb.cone, pb.atIndex, pb.atTotal⟩, pb.leftKan⟩
  markedPullback a b mark :=
    let atIndex := Classical.choice mark.1
    let atTotal := Classical.choice mark.2
    ⟨⟨SignatureNativeDependentSortPullbacks.chosenPullback a b atIndex atTotal,
      SignatureNativeGuardedCellModelsPullbacks.nativeIndexPullback a b atIndex atTotal,
      SignatureNativeGuardedCellModelsPullbacks.nativeTotalPullback a b atIndex atTotal⟩,
      SignatureNativeDependentSortPullbacks.left_marked a b atIndex atTotal⟩
  rightFib := SignatureNativePrefixMatchingLimits.rightMatchingNative B
  leftMarked := SignatureNativeDependentMappingPaths.left_marked

/-- The accumulated marked arrows form the actual inherited roof system. -/
def hypercovers (P : Prefix B) : HypercoverSystem (D := P.models) P.Marked where
  identities := P.identityMarked
  composition one next := P.composeMarked one next
  isomorphisms found := found.elim P.isoMarked
  baseChange a b mark :=
    let selected := P.markedPullback a b mark
    ⟨selected.val.cone, selected.property⟩

variable (old : Prefix B)

/-- A guard introduces a strict value. Every previous matching test is retained. -/
def guard (rule : SignatureNativeGuardedCellModels.Rule old.carrier)
    (evaluate : ∀ {X Y : old.models.Obj} (f : old.models.Hom X Y), Evaluation rule (old.paths f)) : Prefix B where
  models := SignatureNativeGuardedCellModels.category rule
  carrier := SignatureNativeGuardedPrefixPaths.extendedCarrier rule
  paths := extendPaths rule old.paths evaluate
  Fibration f := old.Fibration f.old
  Marked f := old.Marked f.old
  coreMarked h := old.coreMarked h
  coreFib h := old.coreFib h
  identityMarked X := old.identityMarked X.old
  composeFib a b := old.composeFib a b
  composeMarked a b := old.composeMarked a b
  isoMarked inverse := old.isoMarked ⟨inverse.inv.old,
    congrArg SignatureNativeGuardedCellModels.Arrow.old inverse.forward_inv,
    congrArg SignatureNativeGuardedCellModels.Arrow.old inverse.inv_forward⟩
  markedFib h := old.markedFib h
  terminal := SignatureNativePrefixMatchingLimits.extendTerminal rule old.terminal
  terminalFib X := old.terminalFib X.old
  pullback a b fib :=
    let chosen := old.pullback a.old b.old fib
    let lifted := SignatureNativeGuardedCellModelsPullbacks.chosenPullback a b chosen.1.cone
      ⟨chosen.1.atIndex.jointlyMonic, chosen.1.atTotal⟩
    ⟨⟨lifted, chosen.1.atIndex, chosen.1.atTotal⟩, chosen.2⟩
  markedPullback a b mark :=
    let chosen := old.markedPullback a.old b.old mark
    let lifted := SignatureNativeGuardedCellModelsPullbacks.chosenPullback a b chosen.val.cone
      ⟨chosen.val.atIndex.jointlyMonic, chosen.val.atTotal⟩
    ⟨⟨lifted, chosen.val.atIndex, chosen.val.atTotal⟩, chosen.property⟩
  rightFib f := old.rightFib f.old
  leftMarked f := old.leftMarked f.old

open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativePrefixUniversePullbacks (chosenPullback leftKan leftUniform)
open SignatureNativePrefixUniverseMatchingComposition (identityUniform composeKan composeUniform inverseUniform)

/-- A universe appends a relative test for its newly selected family. -/
def adjoinUniverse (S : Shape old.paths) : Prefix B where
  models := SignatureNativePrefixUniverseModels.category S
  carrier := SignatureNativePrefixUniversePaths.extendedCarrier (S := S)
  paths := SignatureNativePrefixUniverseShapes.paths S
  Fibration f := old.Fibration f.old × Kan Cofibrations.original (matchingMap f)
  Marked f := old.Marked f.old ∧ Nonempty (UniformFillers (over := matchingMap f) Cofibrations.original)
  coreMarked h := old.coreMarked h.1
  coreFib h := old.coreFib h.1
  identityMarked X := ⟨old.identityMarked X.old, ⟨identityUniform X⟩⟩
  composeFib {_ _ _} {a b} first next := ⟨old.composeFib first.1 next.1, composeKan a b first.2 next.2⟩
  composeMarked {_ _ _} {a b} first next := ⟨old.composeMarked first.1 next.1,
    ⟨composeUniform a b (Classical.choice first.2) (Classical.choice next.2)⟩⟩
  isoMarked {_ _} {f} inverse := ⟨old.isoMarked ⟨inverse.inv.old,
    congrArg SignatureNativePrefixUniverseModels.Arrow.old inverse.forward_inv,
    congrArg SignatureNativePrefixUniverseModels.Arrow.old inverse.inv_forward⟩,
    ⟨inverseUniform f inverse⟩⟩
  markedFib h := ⟨old.markedFib h.1, (Classical.choice h.2).kan⟩
  terminal := SignatureNativePrefixUniverseTerminal.extendTerminal S old.terminal
  terminalFib X := ⟨old.terminalFib X.old, SignatureNativePrefixUniverseTerminal.matchingKan S X (old.terminal.arrow X.old)⟩
  pullback a b fib :=
    let chosen := old.pullback a.old b.old fib.1
    let lifted := chosenPullback a b chosen.1.cone fib.2
    ⟨⟨lifted, chosen.1.atIndex, chosen.1.atTotal⟩, ⟨chosen.2, leftKan a b chosen.1.cone fib.2⟩⟩
  markedPullback a b mark :=
    let chosen := old.markedPullback a.old b.old mark.1
    let uniform := Classical.choice mark.2
    let lifted := chosenPullback a b chosen.val.cone uniform.kan
    ⟨⟨lifted, chosen.val.atIndex, chosen.val.atTotal⟩, ⟨chosen.property,
      ⟨SignatureNativePrefixUniversePullbacks.leftUniform a b chosen.val.cone uniform.kan uniform⟩⟩⟩
  rightFib f := ⟨old.rightFib f.old, SignatureNativePrefixUniversePaths.rightKan f⟩
  leftMarked f := ⟨old.leftMarked f.old, ⟨SignatureNativePrefixUniversePaths.leftUniform f⟩⟩

def Supported (S : Shape old.paths) :=
  ∀ {X Y Z : old.models.Obj} (a : old.models.Hom X Z) (b : old.models.Hom Y Z) (fib : old.Fibration b),
    AtPullback S (old.pullback a b fib).1.cone

def generated_supported {S : Shape old.paths} (formed : Generated old.paths S) : old.Supported S :=
  fun a b fib =>
    let chosen := old.pullback a b fib
    SignatureNativePrefixExactExpressions.preserves
      (⟨chosen.1.cone, chosen.1.atIndex, chosen.1.atTotal,
        old.coreFib chosen.2⟩ : Selected old.carrier a b) formed

/-- The newly declared total family is itself supported at the mixed matching
    pullback, using the exact arity cone behind that particular declaration. -/
def universe_total_supported {S : Shape old.paths} (supported : old.Supported S) :
    (old.adjoinUniverse S).Supported (SignatureNativePrefixUniverseShapes.declaredTotal S) :=
  fun a b fib => SignatureNativePrefixUniversePullbacks.presheafTotal a b
    (old.pullback a.old b.old fib.1).1.cone fib.2 (supported a.old b.old fib.1)

def universe_weaken_supported {S T : Shape old.paths} (supported : old.Supported T) :
    (old.adjoinUniverse S).Supported (SignatureNativePrefixUniverseShapes.weaken S T) :=
  fun a b fib => supported a.old b.old fib.1

end Prefix

end
end NatCubical.Glue.Sections.SignatureNativeMixedPrefixes
