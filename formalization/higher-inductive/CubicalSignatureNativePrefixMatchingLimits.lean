import CubicalSignatureNativeGuardedTerminal
import CubicalSignatureNativeGuardedPrefixPaths

namespace NatCubical.Glue.Sections.SignatureNativePrefixMatchingLimits

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Index Total Paths)
open SignatureNativeGuardedPrefixPaths (Evaluation extendedCarrier extendPaths)
open SignatureNativeGuardedCellModels (Rule Model Arrow)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback Preserved nativeCarrier chosenPullback)
open SignatureNativeDependentFibrations (Chosen mappingPathRight)
open SignatureNativeGuardedTerminal (terminalSort toTerminal toTerminal_unique terminalKan)
open SignatureNativeGuardedCellFilling (inclusion)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Pullback)
open RoofLocalization (Functor)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}

abbrev Matching (carrier : Functor C (SignatureNativeDependentSorts.category B)) {X Y : C.Obj} (f : C.Hom X Y) :=
  Chosen (carrier.map f)

structure Terminal (carrier : Functor C (SignatureNativeDependentSorts.category B)) where
  obj : C.Obj
  arrow : ∀ X, C.Hom X obj
  unique : ∀ {X} (f : C.Hom X obj), f = arrow X
  fibration : ∀ X, Matching carrier (arrow X)
  sectionMap : Map (Index (carrier.obj obj)) (Total (carrier.obj obj))
  section_over : sectionMap.thenMap (carrier.obj obj).projection.value = Map.identityMap _
  retract : (carrier.obj obj).projection.value.thenMap sectionMap = Map.identityMap _

structure Selected (carrier : Functor C (SignatureNativeDependentSorts.category B))
    {X Y Z : C.Obj} (a : C.Hom X Z) (b : C.Hom Y Z) where
  cone : Pullback a b
  atIndex : TotalPullback (carrier.map a).index.value (carrier.map b).index.value
    (carrier.map cone.left).index.value (carrier.map cone.right).index.value
  atTotal : TotalPullback (carrier.map a).total.value (carrier.map b).total.value
    (carrier.map cone.left).total.value (carrier.map cone.right).total.value
  leftKan : Matching carrier cone.left

/-- Chosen terminal object and matching pullbacks, with their exact presheaf squares. -/
structure Limits (carrier : Functor C (SignatureNativeDependentSorts.category B)) where
  terminal : Terminal carrier
  pullback : ∀ {X Y Z : C.Obj} (a : C.Hom X Z) (b : C.Hom Y Z),
    Matching carrier b → Selected carrier a b

def native (B : Context.{u}) : Limits (nativeCarrier B) where
  terminal :=
    ⟨terminalSort B, toTerminal, fun {_} f => toTerminal_unique _ f, terminalKan,
      Map.identityMap _, rfl, rfl⟩
  pullback a b fib := {
    cone := SignatureNativeDependentKanPullbacks.chosenPullback a b fib.index fib.matching
    atIndex := SignatureNativeDependentKanPullbacks.presheafIndex a b fib.index fib.matching
    atTotal := SignatureNativeDependentKanPullbacks.presheafTotal a b fib.index fib.matching
    leftKan := ⟨SignatureNativeDependentKanPullbacks.leftIndexKan a b fib.index fib.matching,
      SignatureNativeDependentKanPullbacks.leftMatchingKan a b fib.index fib.matching⟩
  }

variable {carrier : Functor C (SignatureNativeDependentSorts.category B)} (rule : Rule carrier)

section Terminal

variable (terminal : Terminal carrier)

private theorem projection_injective {d : Nat} {a b : (Total (carrier.obj terminal.obj)).At d}
    (same : (carrier.obj terminal.obj).projection.value.apply a = (carrier.obj terminal.obj).projection.value.apply b) :
    a = b :=
  (congrArg (fun map => map.apply a) terminal.retract).symm.trans
    ((congrArg terminal.sectionMap.apply same).trans (congrArg (fun map => map.apply b) terminal.retract))

private def terminalModel : Model rule where
  old := terminal.obj
  value := (rule.index terminal.obj).thenMap terminal.sectionMap
  over := congrArg (rule.index terminal.obj).thenMap terminal.section_over
  onBoundary := Map.equal_of_apply_eq fun point => projection_injective terminal
    (congrArg (fun map => map.apply point) (
      (congrArg ((inclusion (rule.arity.face terminal.obj)).thenMap (rule.index terminal.obj)).thenMap
        terminal.section_over).trans (rule.boundary_over terminal.obj).symm))

private def terminalArrow (X : Model rule) : Arrow X (terminalModel rule terminal) where
  old := terminal.arrow X.old
  preserves := Map.equal_of_apply_eq fun point => projection_injective terminal (
    ((carrier.map (terminal.arrow X.old)).commutes_at (X.value.apply point)).symm.trans
      ((congrArg (carrier.map (terminal.arrow X.old)).index.value.apply
        (congrArg (fun map => map.apply point) X.over)).trans
        ((congrArg (fun map => map.apply point) (rule.index_natural (terminal.arrow X.old))).trans
          (congrArg (fun map => map.apply ((rule.arity.change (terminal.arrow X.old)).apply point))
            (terminalModel rule terminal).over).symm)))

def extendTerminal : Terminal (extendedCarrier rule) where
  obj := terminalModel rule terminal
  arrow := terminalArrow rule terminal
  unique f := Arrow.ext (terminal.unique f.old)
  fibration X := terminal.fibration X.old
  sectionMap := terminal.sectionMap
  section_over := terminal.section_over
  retract := terminal.retract

end Terminal

/-- Guarded constructors extend by pairing actual outputs. The selected
    matching pullback and both carrier squares are retained at the next prefix. -/
def extend (previous : Limits carrier) : Limits (extendedCarrier rule) where
  terminal := extendTerminal rule previous.terminal
  pullback a b fib :=
    let old := previous.pullback a.old b.old fib
    let supplied : Preserved (carrier := carrier) old.cone := ⟨old.atIndex.jointlyMonic, old.atTotal⟩
    ⟨chosenPullback a b old.cone supplied, old.atIndex, old.atTotal, old.leftKan⟩

/-- The right projections of the chosen path diagram have native matching operations. -/
def RightMatching (P : Paths carrier) :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), Matching carrier (P f).right

def rightMatchingNative (B : Context.{u}) :
    RightMatching (SignatureNativePrefixPaths.native B) :=
  fun f => mappingPathRight f

def rightMatchingExtend {P : Paths carrier}
    (evaluate : ∀ {X Y : C.Obj} (f : C.Hom X Y), Evaluation rule (P f))
    (previous : RightMatching P) : RightMatching (extendPaths rule P evaluate) :=
  fun f => previous f.old

end
end NatCubical.Glue.Sections.SignatureNativePrefixMatchingLimits
