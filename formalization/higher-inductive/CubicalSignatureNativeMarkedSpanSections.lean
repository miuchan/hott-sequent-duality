import CubicalSignatureNativeFixedCodeLineTransport
import CubicalSignatureAlgebraMapPathPostcomposition

namespace NatCubical.Glue.Sections.SignatureNativeMarkedSpanSections

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow category)
open SignatureNativeFixedCodeLineTransport (EndpointSpan)
open RelativeMapHomotopy (concatenate concatenate_left concatenate_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} (span : EndpointSpan ends)

def chosen (side : Bool) : UniformFillers (over := (span.leg side).value) Cofibrations.original :=
  Classical.choice (span.cover side)

private abbrev contraction (side : Bool) := (chosen span side).contractedFibres

/-- Each original marked leg has a strict section, with its own
    natural contraction in the fibres of that leg. -/
def sections (side : Bool) : Arrow (ends side) span.apex where
  value := (contraction span side).centre
  over point := ((span.leg side).over ((contraction span side).centre.apply point)).symm.trans
    (congrArg (ends side).family.projection.apply ((contraction span side).sectionAt point))

theorem section_leg (side : Bool) : (sections span side).thenFamily (span.leg side) = (category A).id (ends side) :=
  FamilyMap.equal_of_value_eq (contraction span side).sectionAt

private abbrev over := span.apex.family.projection

def half (side : Bool) : RelativeMapHomotopy (over span) (over span) where
  line := (contraction span side).line
  natural := (contraction span side).natural
  lineAt point := ((span.leg side).over ((contraction span side).line point)).symm.trans
    ((congrArg (ends side).family.projection.apply ((contraction span side).overLine point)).trans
      ((((ends side).family.projection.natural ((span.leg side).value.apply point) CubeSub.weaken)).symm.trans
        (congrArg (A.restrict · CubeSub.weaken) ((span.leg side).over point))))

theorem half_lower (side : Bool) : (half span side).atEnd false = (span.leg side).thenFamily (sections span side) :=
  FamilyMap.equal_of_value_eq (contraction span side).lower

theorem half_upper (side : Bool) : (half span side).atEnd true = (category A).id span.apex :=
  FamilyMap.equal_of_value_eq (contraction span side).upper

private theorem join : (half span false).atEnd true = (half span true).reverse.atEnd false :=
  FamilyMap.equal_of_value_eq fun point =>
    (congrArg (fun arrow => arrow.value.apply point) (half_upper span false)).trans
      (((half span true).reverse_end point false).trans
        (congrArg (fun arrow => arrow.value.apply point) (half_upper span true))).symm

/-- Travel from the chosen lower section through the original apex
    to the chosen upper section, keeping the entire parameter fixed. -/
def crossing : RelativeMapHomotopy (over span) (over span) :=
  concatenate span.apex.kan (half span false) (half span true).reverse (join span)

theorem crossing_end (side : Bool) : (crossing span).atEnd side = (span.leg side).thenFamily (sections span side) := by
  cases side with
  | false => exact (concatenate_left span.apex.kan (half span false) (half span true).reverse (join span)).trans (half_lower span false)
  | true =>
    exact (concatenate_right span.apex.kan (half span false) (half span true).reverse (join span)).trans
      ((FamilyMap.equal_of_value_eq fun point => (half span true).reverse_end point true).trans (half_lower span true))

end
end NatCubical.Glue.Sections.SignatureNativeMarkedSpanSections
