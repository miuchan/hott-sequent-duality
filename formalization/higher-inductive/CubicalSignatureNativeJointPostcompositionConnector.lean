import CubicalSignatureNativeJointPathPostcomposition
import CubicalSignatureNativeJointRefinementConnector

namespace NatCubical.Glue.Sections.SignatureNativeJointPostcompositionConnector

open SignatureIdentityCompiler (Context)
open SignatureNativeJointMappingPathFactorization
open SignatureNativeJointPathPostcomposition (postPair postRefined postPair_preserves postApex_graph)
open SignatureNativeJointRefinementConnector
  (leftTotal rightTotal totalKan leftTotal_preserves rightTotal_preserves left_uniform restrictedJointKan
   normalizedName normalizedName_left normalizedName_right)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {E Q L R T A B C : Context.{u}} {over : Map E Q}
  {leftOver : Map L A} {rightOver : Map R B} {nextOver : Map T C}
  {leftBase : Map Q A} {rightBase : Map Q B} {nextBase : Map B C}
  (left : FamilyMap over leftOver leftBase) (right : FamilyMap over rightOver rightBase)
  (next : FamilyMap rightOver nextOver nextBase)

private abbrev step := postRefined left right next
private abbrev reindex := postPair (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) next
private abbrev base := (forget (step left right next)).thenMap ((forget right).thenMap over)

abbrev prior : FamilyMap (base left right next) ((forget right).thenMap over) (Map.identityMap Q) :=
  leftTotal (reindex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) next) (step left right next)

abbrev after : FamilyMap (base left right next) ((forget (right.thenFamily next)).thenMap over) (Map.identityMap Q) :=
  rightTotal (reindex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) next) (step left right next)

theorem fixed_left :
    (prior left right next).value.thenMap (refinedLeft left right).value =
      (after left right next).value.thenMap (refinedLeft left (right.thenFamily next)).value :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun pair => pair.val.2.val.1) ((SignatureNativeJointRefinementConnector.right (step left right next)).over point).symm

theorem fixed_right :
    (prior left right next).value.thenMap ((refinedRight right).value.thenMap next.value) =
      (after left right next).value.thenMap (refinedRight (right.thenFamily next)).value :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun pair => pair.val.1.val.1) ((SignatureNativeJointRefinementConnector.right (step left right next)).over point).symm

variable (leftKan : Kan Cofibrations.original leftOver) (rightKan : Kan Cofibrations.original rightOver)
  (nextKan : Kan Cofibrations.original nextOver)
  (uniformLeft : UniformFillers (over := matchLeft left) Cofibrations.original)

private abbrev innerOld := jointKan left right uniformLeft rightKan
private abbrev innerNext := jointKan left (right.thenFamily next) uniformLeft nextKan

/-- The two lifts use a common connector over the original arity. -/
def chosen : Kan Cofibrations.original (base left right next) :=
  totalKan (reindex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) next)
    (step left right next) (innerOld left right rightKan uniformLeft) (innerNext left right next nextKan uniformLeft)
    (pairKan leftKan rightKan)

theorem prior_preserves :
    (prior left right next).Preserves (chosen left right next leftKan rightKan nextKan uniformLeft)
      (simultaneousKan left right leftKan rightKan uniformLeft) :=
  leftTotal_preserves (reindex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) next)
    (step left right next) (innerOld left right rightKan uniformLeft) (innerNext left right next nextKan uniformLeft)
    (pairKan leftKan rightKan)

theorem after_preserves (preserves : next.Preserves rightKan nextKan) :
    (after left right next).Preserves (chosen left right next leftKan rightKan nextKan uniformLeft)
      (simultaneousKan left (right.thenFamily next) leftKan nextKan uniformLeft) :=
  rightTotal_preserves (reindex (leftBase := leftBase) (leftOver := leftOver) (rightBase := rightBase) next)
    (step left right next) (innerOld left right rightKan uniformLeft) (innerNext left right next nextKan uniformLeft)
    (pairKan leftKan rightKan) (pairKan leftKan nextKan) (postPair_preserves next leftKan rightKan nextKan preserves)

def prior_uniform : UniformFillers (over := (prior left right next).value) Cofibrations.original :=
  left_uniform (step left right next) (innerNext left right next nextKan uniformLeft)

def restricted_kan : Kan Cofibrations.original
    (originalJoint (SignatureNativeJointRefinementConnector.left (step left right next))
      (SignatureNativeJointRefinementConnector.right (step left right next))) :=
  restrictedJointKan (step left right next) (innerNext left right next nextKan uniformLeft)

section Names

variable {N : Context.{u}} (name : Map N E)
private abbrev rawOld := name.thenMap (graph right)
private abbrev rawNext := name.thenMap (graph (right.thenFamily next))

variable (moveOld : RelativeMapHomotopy ((rawOld right name).thenMap (joint left right)) (joint left right))
  (moveNext : RelativeMapHomotopy ((rawNext right next name).thenMap (joint left (right.thenFamily next)))
    (joint left (right.thenFamily next)))
  (startsOld : (moveOld.atEnd false).value = rawOld right name)
  (startsNext : (moveNext.atEnd false).value = rawNext right next name)

private theorem graph_pair : (rawOld right name).thenMap (step left right next).value =
    (Map.identityMap N).thenMap (rawNext right next name) :=
  congrArg name.thenMap (postApex_graph right next)

/-- Either complete normalization name reads exactly at its leg of
    the common connector, with the same exterior parameter. -/
abbrev connectorName :=
  normalizedName (step left right next) (Map.identityMap N) (rawOld right name) (rawNext right next name)
    (graph_pair left right next name) moveOld moveNext startsOld startsNext (innerNext left right next nextKan uniformLeft)

theorem name_prior :
    (connectorName left right next nextKan uniformLeft name moveOld moveNext startsOld startsNext).thenMap
      (prior left right next).value = (moveOld.atEnd true).value := rfl

theorem name_after :
    (connectorName left right next nextKan uniformLeft name moveOld moveNext startsOld startsNext).thenMap
      (after left right next).value = (moveNext.atEnd true).value :=
  normalizedName_right (step left right next) (Map.identityMap N) (rawOld right name) (rawNext right next name)
    (graph_pair left right next name) moveOld moveNext startsOld startsNext (innerNext left right next nextKan uniformLeft)

end Names
end
end NatCubical.Glue.Sections.SignatureNativeJointPostcompositionConnector
