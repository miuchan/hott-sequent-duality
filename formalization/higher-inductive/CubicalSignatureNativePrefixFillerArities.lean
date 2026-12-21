import CubicalSignatureNativePrefixTestArities
import CubicalSignatureBrownMappingPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixFillerArities

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape endpointMorphism pathMorphism pullback left right lift)
open SignatureNativePrefixExactExpressions (Generated)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open BrownMappingPaths (relativeLower relativeLowerUniform)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {S V Q : Shape P} (over : Morphism V Q)

/-- A relative lower request keeps one whole base path and its specified initial member. -/
def lowerRequests : Shape P :=
  pullback over (endpointMorphism Q false)

private theorem lower_agrees (X : C.Obj) :
    ((endpointMorphism V false).map X).thenMap (over.map X) =
      ((pathMorphism over).map X).thenMap ((endpointMorphism Q false).map X) :=
  Map.equal_of_apply_eq fun line => ((over.map X).natural line (CubeSub.close false)).symm

/-- The actual relative lower map is already an evaluated expression. -/
def lower : Morphism (pathShape V) (lowerRequests over) :=
  lift over (endpointMorphism Q false) (endpointMorphism V false) (pathMorphism over) (lower_agrees over)

theorem lower_exact (X : C.Obj) : (lower over).map X = relativeLower (over.map X) :=
  Map.equal_of_apply_eq fun _ => rfl

variable (cap : Morphism S V) (trace : Morphism S (pathShape Q))
  (starts : cap.thenMap over = trace.thenMap (endpointMorphism Q false))

/-- The based input reads its actual method and entire contraction, with
    equality of the lower observations before any filler is selected. -/
def request : Morphism S (lowerRequests over) :=
  lift over (endpointMorphism Q false) cap trace
    (fun X => congrArg (fun move => move.map X) starts)

/-- Enlarge the actual input by all complete lifts, rather than requiring
    the written J computation to choose a strictly natural one. -/
def fillers : Shape P :=
  pullback (request over cap trace starts) (lower over)

def argument : Morphism (fillers over cap trace starts) S :=
  left (request over cap trace starts) (lower over)

def whole : Morphism (fillers over cap trace starts) (pathShape V) :=
  right (request over cap trace starts) (lower over)

/-- The chosen upper evaluation is independent of choosing a section of
    the filler projection and preserves the whole earlier model motion. -/
def upper : Morphism (fillers over cap trace starts) V :=
  (whole over cap trace starts).thenMap (endpointMorphism V true)

theorem whole_cap :
    (whole over cap trace starts).thenMap (endpointMorphism V false) =
      (argument over cap trace starts).thenMap cap := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun item => item.val.1) point.property

theorem whole_base :
    (whole over cap trace starts).thenMap (pathMorphism over) =
      (argument over cap trace starts).thenMap trace := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact congrArg (fun item => item.val.2) point.property

theorem upper_over :
    (upper over cap trace starts).thenMap over =
      ((argument over cap trace starts).thenMap trace).thenMap (endpointMorphism Q true) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  have named := congrArg (fun item => item.val.2) point.property
  exact ((over.map X).natural point.val.2 (CubeSub.close true)).symm.trans
    (congrArg (fun name => (Q.space X).restrict name (CubeSub.close true)) named)

/-- At each model the actual input projection inherits the uniform lifts of
    the relative lower path map, including preservation of the full cap. -/
def argumentUniform (X : C.Obj) (kan : Kan Cofibrations.original (over.map X)) :
    UniformFillers (over := (argument over cap trace starts).map X) Cofibrations.original :=
  (relativeLowerUniform (over.map X) kan).pullback ((request over cap trace starts).map X)

def generated (s : Generated P S) (v : Generated P V) (q : Generated P Q) :
    Generated P (fillers over cap trace starts) :=
  .compatible (request over cap trace starts) (lower over) s (.paths v)
    (.compatible over (endpointMorphism Q false) v (.paths q) q)

section Reversal

open SquareAxes (swapFresh)

private theorem reverse_swap (d : Nat) :
    (reverseLineSub d).lift.thenDo (swapFresh d) = (swapFresh d).thenDo (reverseLineSub (d+1)) := by
  funext axis
  exact Fin.cases rfl (fun later => Fin.cases rfl (fun _ => rfl) later) axis

/-- Reversing the inner path coordinate commutes with the native whole
    motion along the independent outer mapping-path coordinate. -/
def reverse (shape : Shape P) : Morphism (pathShape shape) (pathShape shape) where
  map X := ⟨fun {d} line => (shape.space X).restrict line (reverseLineSub d),
    fun line sub => restrict_reverseLine_lift (shape.space X) line sub⟩
  natural {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    exact ((shape.change f).natural point (reverseLineSub d)).symm
  preserves {_ Y} f := by
    apply Map.equal_of_apply_eq
    intro d point
    let D := shape.space Y
    let line := (shape.motion f).apply point
    have moved := (shape.motion f).natural point (reverseLineSub d)
    exact (congrArg (fun value => D.restrict value (swapFresh d)) moved).symm.trans
      ((D.compose line (reverseLineSub d).lift (swapFresh d)).trans
        ((congrArg (D.restrict line) (reverse_swap d)).trans (D.compose line (swapFresh d) (reverseLineSub (d+1))).symm))

/-- In the reflexive instance this is the entire propositional beta line.
    Its lower side reads J and its upper side reads the specified method. -/
def reversedFill : Morphism (fillers over cap trace starts) (pathShape V) :=
  (whole over cap trace starts).thenMap (reverse V)

theorem reversedFill_false :
    (reversedFill over cap trace starts).thenMap (endpointMorphism V false) =
      upper over cap trace starts := by
  apply Morphism.ext
  funext X
  exact Map.equal_of_apply_eq fun point => restrict_reverseLine_close (V.space X) point.val.2 false

theorem reversedFill_true :
    (reversedFill over cap trace starts).thenMap (endpointMorphism V true) =
      (argument over cap trace starts).thenMap cap := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact (restrict_reverseLine_close (V.space X) point.val.2 true).trans (congrArg (fun item => item.val.1) point.property)

theorem reversedFill_base :
    (reversedFill over cap trace starts).thenMap (pathMorphism over) =
      ((argument over cap trace starts).thenMap trace).thenMap (reverse Q) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d point
  exact (((over.map X).natural point.val.2 (reverseLineSub d)).symm).trans
    (congrArg (fun line => (Q.space X).restrict line (reverseLineSub d))
      (congrArg (fun item => item.val.2) point.property))

end Reversal

section Test

open SignatureNativePrefixTestArities (Tests OldTests DisplayFibration Derived)

variable {test : Tests.{u}} {old : OldTests (C := C)}

/-- Both literal compatibility cones are derived whenever the display and
    its relative lower path projection pass the test-fibration checks. -/
def derived (display : DisplayFibration test over) (corner : DisplayFibration test (lower over))
    (s : Derived test P old S) (v : Derived test P old V) (q : Derived test P old Q) :
    Derived test P old (fillers over cap trace starts) :=
  .compatible (request over cap trace starts) (lower over) (.inr corner) s (.paths v)
    (.compatible over (endpointMorphism Q false) (.inl display) v (.paths q) q)

end Test

section Shared

variable {L R : Shape P} (first : Morphism L S) (next : Morphism R S)

/-- Two independently opened endpoint computations keep the same original
    argument before a new guard clock is adjoined. -/
def shared : Shape P := pullback first next

def sharedFirst : Morphism (shared first next) L := left first next

def sharedNext : Morphism (shared first next) R := right first next

def sharedArgument : Morphism (shared first next) S := (sharedFirst first next).thenMap first

theorem sharedArgument_next :
    sharedArgument first next = (sharedNext first next).thenMap next :=
  Morphism.ext (funext fun X => SignatureNativePrefixArityLimits.square first next X)

def sharedUniform (X : C.Obj)
    (firstUniform : UniformFillers (over := first.map X) Cofibrations.original)
    (nextUniform : UniformFillers (over := next.map X) Cofibrations.original) :
    UniformFillers (over := (sharedArgument first next).map X) Cofibrations.original :=
  (nextUniform.pullback (first.map X)).compose firstUniform

end Shared

end
end NatCubical.Glue.Sections.SignatureNativePrefixFillerArities
