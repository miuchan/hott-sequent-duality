import CubicalSignatureNativeCodeLinePullbacks

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineInitiality

open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativeUniverseRoofs (Model Arrow Marked category)
open SignatureNativeCodeLinePullbacks (Cylinder lineFamily readLine name_readLine)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedDerivedInitiality
  (Initial nerveContraction)

universe u

noncomputable section

def emptyDisplay (B : Context.{u}) : Displayed.{u+1,u} B where
  fibre _ := PEmpty.{u+1}
  restrict value _ := value.elim
  identity value := value.elim
  compose value _ _ := value.elim
  congruent := by
    intro d e parameter value
    exact value.elim

def emptyFamily (B : Context.{u}) : Model B where
  family := emptyDisplay B
  kan := {
    compose box _ := box.cap.2.elim
    atUpper box _ := box.cap.2.elim
    natural box _ _ := box.cap.2.elim
    full box _ _ := box.cap.2.elim }

def emptyArrow {B : Context.{u}} (target : Model B) : Arrow (emptyFamily B) target where
  value := ⟨fun point => point.2.elim, fun point _ => point.2.elim⟩
  over point := point.2.elim

theorem emptyArrow_unique {B : Context.{u}} (target : Model B) (other : Arrow (emptyFamily B) target) :
    other = emptyArrow target :=
  FamilyMap.equal_of_value_eq fun point => point.2.elim

def emptyInitial (B : Context.{u}) : Initial (D := category B) (emptyFamily B) :=
  ⟨emptyArrow, emptyArrow_unique⟩

/-- The actual initial whole-cylinder family is named by an actual Russell code line. -/
def emptyLine (B : Context.{u}) : NamedLine B russellUniverse.{u} :=
  readLine (emptyFamily (Cylinder B)).classify

theorem emptyLine_family (B : Context.{u}) : lineFamily (emptyLine B) = emptyFamily (Cylinder B) :=
  (congrArg Russell.decodeFibrant (name_readLine (emptyFamily (Cylinder B)).classify)).trans
    (Russell.decodeFibrant_classify _)

def lineInitial (B : Context.{u}) : Initial (D := category (Cylinder B)) (lineFamily (emptyLine B)) :=
  (emptyLine_family B).symm ▸ emptyInitial (Cylinder B)

/-- All nerve degrees contract to the graph of the unique map from the actual empty code line. -/
def initialRoofContraction {B : Context.{u}} (target : Model (Cylinder B)) :=
  nerveContraction (lineInitial B) Marked
    ((SignatureNativeUniverseRoofs.hypercovers (Cylinder B)).identities (lineFamily (emptyLine B))) target

end
end NatCubical.Glue.Sections.SignatureNativeCodeLineInitiality
