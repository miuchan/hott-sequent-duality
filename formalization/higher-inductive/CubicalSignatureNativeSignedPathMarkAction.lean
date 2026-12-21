import CubicalSignatureNativeMappingPathMarkAction
import CubicalSignatureNativeSignedRestrictionMatching

namespace NatCubical.Glue.Sections.SignatureNativeSignedPathMarkAction

open SignatureIdentityCompiler (Context)
open SignatureNativeCodeLinePullbacks (Cylinder)
open SignatureNativeFixedCodeLineTransport (Line Move category)
open SignatureNativeUniverseRoofs (Model Marked)
open SignatureNativeSignedMappingPathFactor
  (middle read signed nameMove nameMove_reads read_signed read_injective read_first read_last left right)
open SignatureNativeMappingPathBaseChange (Square mapped graph_reads first_reads last_reads)
open SignatureNativeSignedRestrictionMatching (Chart)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {A : Context.{u}} {ends : Bool → Model A} {X Y X' Y' : Line ends}
  {f : Move ends X Y} {g : Move ends X' Y'} (source : Move ends X X') (target : Move ends Y Y')
  (commutes : (category ends).thenDo source g = (category ends).thenDo f target)

abbrev ambientSquare : Square f.whole g.whole (Map.identityMap (Cylinder A)) :=
  ⟨source.whole, target.whole, congrArg (fun m => m.whole.value) commutes⟩

private theorem sees_sign (side : Bool) {d : Nat} (p : (ends side).family.total.At d) :
    ((read f).thenFamily (mapped (ambientSquare source target commutes))).value.apply
      (((middle f).include side).value.apply p) = (signed g side).value.apply p := by
  have actual := congrArg (fun m => m.apply ((X.include side).value.apply p))
    (graph_reads (ambientSquare source target commutes))
  exact (congrArg (mapped (ambientSquare source target commutes)).value.apply (read_signed f side p)).trans
    (actual.trans (congrArg (SignatureNativeUniverseMappingPaths.graph g.whole).value.apply
      (congrArg (fun m => m.apply p) (source.signed side))))

/-- The actual mapping path of a strict signed square applies the
source arrow to the first point and the target arrow to the whole
trajectory, then uses the original signed alignment. -/
def action : Move ends (middle f) (middle g) :=
  nameMove g ((read f).thenFamily (mapped (ambientSquare source target commutes))) (sees_sign source target commutes)

theorem action_reads :
    (action source target commutes).whole.thenFamily (read g) =
      (read f).thenFamily (mapped (ambientSquare source target commutes)) :=
  nameMove_reads _ _ _

theorem action_left :
    (category ends).thenDo (action source target commutes) (left g) =
      (category ends).thenDo (left f) source := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d p
  exact (congrArg (SignatureNativeUniverseMappingPaths.first g.whole).value.apply
    (congrArg (fun m => m.value.apply p) (action_reads source target commutes))).trans
    (congrArg (fun m => m.apply ((read f).value.apply p)) (first_reads (ambientSquare source target commutes)))

theorem action_right :
    (category ends).thenDo (action source target commutes) (right g) =
      (category ends).thenDo (right f) target := by
  apply Move.ext ends
  apply FamilyMap.equal_of_value_eq
  intro d p
  exact (congrArg (SignatureNativeUniverseMappingPaths.last g.whole).value.apply
    (congrArg (fun m => m.value.apply p) (action_reads source target commutes))).trans
    (congrArg (fun m => m.apply ((read f).value.apply p)) (last_reads (ambientSquare source target commutes)))

/-- Original marking of the source change and a relative Kan target
change suffice for an original mark on the actual signed mapping
path action over their common full cylinder. -/
def actionUniform (sourceUniform : UniformFillers (over := source.whole.value) Cofibrations.original)
    (targetKan : Kan Cofibrations.original target.whole.value) :
    UniformFillers (over := (action source target commutes).whole.value) Cofibrations.original :=
  SignatureNativeSignedRestrictionMatching.uniform (Chart.mappingPath f) (Chart.mappingPath g)
    (mapped (ambientSquare source target commutes))
    (SignatureNativeMappingPathMarkAction.uniform (ambientSquare source target commutes) sourceUniform targetKan)
    (action source target commutes) (action_reads source target commutes).symm

theorem actionMarked (sourceMarked : Marked source.whole) (targetMarked : Marked target.whole) :
    Marked (action source target commutes).whole :=
  ⟨actionUniform source target commutes (Classical.choice sourceMarked) (Classical.choice targetMarked).kan⟩

end
end NatCubical.Glue.Sections.SignatureNativeSignedPathMarkAction
