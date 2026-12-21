import CubicalSignatureNativePrefixUniverseModels
import CubicalSignatureNativePrefixMatchingLimits
import CubicalSignatureNativePointedRoofs

namespace NatCubical.Glue.Sections.SignatureNativePrefixUniverseTerminal

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixUniverseModels (Model Arrow forget matchingMap matchingTarget)
open SignatureNativePrefixMatchingLimits (Terminal)
open SignatureNativePointedRoofs (unitFamily unit)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownDenominators (UniformFillers)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  (arity : Shape P)

/-- Put the small constant unit family on the actual arity of the old object. -/
def terminalAt (old : C.Obj) : Model arity :=
  ⟨old, unitFamily (arity.space old)⟩

variable (source : Model arity) {old : C.Obj} (previous : C.Hom source.old old)

/-- The unique family map into the unit display over the specified old arrow. -/
def arrow : Arrow source (terminalAt arity old) where
  old := previous
  value := ⟨(source.projection.thenMap (arity.change previous)).thenMap (unit (arity.space old)).point,
    fun _ => rfl⟩

private theorem unit_ext {d : Nat} {first next : (terminalAt arity old).total.At d}
    (parameter : first.1 = next.1) : first = next :=
  Sigma.ext parameter (heq_of_eq (Subsingleton.elim (α := PUnit.{u+1}) _ _))

theorem arrow_over : (arrow arity source previous).old = previous := rfl

theorem arrow_unique (other : Arrow source (terminalAt arity old)) (over : other.old = previous) :
    other = arrow arity source previous :=
  Arrow.ext over (Map.equal_of_apply_eq fun point =>
    unit_ext arity ((other.value.over point).trans
      (congrArg (fun oldMap => (arity.change oldMap).apply (source.projection.apply point)) over)))

/-- A relative terminal request is exactly a source arity element, including under restriction. -/
def matchingIso : Iso (arity.space source.old) (matchingTarget (arrow arity source previous)) where
  forward := ⟨fun base => ⟨((unit (arity.space old)).point.apply ((arity.change previous).apply base), base), rfl⟩,
    fun base sub => Subtype.ext (Prod.ext
      (((arity.change previous).thenMap (unit (arity.space old)).point).natural base sub) rfl)⟩
  backward := (arity.change previous).pullbackForget (terminalAt arity old).projection
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (unit_ext arity point.property) rfl)

theorem matching_reads :
    source.projection.thenMap (matchingIso arity source previous).forward =
      matchingMap (arrow arity source previous) := rfl

private def isoUniform {A D : Context.{u}} (iso : Iso A D) :
    UniformFillers (over := iso.forward) Cofibrations.original :=
  UniformFillers.retract (larger := Map.identityMap D) {
    intoDomain := iso.forward
    backDomain := iso.backward
    intoBase := Map.identityMap D
    backBase := Map.identityMap D
    intoSquare _ := rfl
    backSquare := iso.forward_backward
    domainCancel := iso.backward_forward
    baseCancel _ := rfl }
    (UniformFillers.identity D Cofibrations.original)

/-- The relative matching map into the terminal display has the source family's Kan operation. -/
def matchingKan : Kan Cofibrations.original (matchingMap (arrow arity source previous)) :=
  (matching_reads arity source previous) ▸
    DependentSum.composedKan (isoUniform (matchingIso arity source previous)).kan source.family.kan

/-- A chosen terminal object of the old prefix extends to a chosen terminal object
    of the new prefix and retains its old carrier matching data. -/
def extendTerminal (previous : Terminal carrier) : Terminal ((forget arity).comp carrier) where
  obj := terminalAt arity previous.obj
  arrow source := arrow arity source (previous.arrow source.old)
  unique other := arrow_unique arity _ _ other (previous.unique other.old)
  fibration source := previous.fibration source.old
  sectionMap := previous.sectionMap
  section_over := previous.section_over
  retract := previous.retract

end
end NatCubical.Glue.Sections.SignatureNativePrefixUniverseTerminal
