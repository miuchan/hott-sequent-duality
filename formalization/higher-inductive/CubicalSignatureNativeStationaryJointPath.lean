import CubicalSignatureNativeJointRefinementConnector

namespace NatCubical.Glue.Sections.SignatureNativeStationaryJointPath

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeJointMappingPathFactorization (Apex forget apexSmall)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)

universe u

noncomputable section

variable {E J Q : Context.{u}} (over : Map E J)

private abbrev identity := FamilyMap.identityFamily over
abbrev Total := Apex (identity over)
abbrev parameter := (forget (identity over)).thenMap over

/-- Both endpoint evaluations live over the same literal joint coordinate. -/
def evaluate (side : Bool) : FamilyMap (parameter over) over (Map.identityMap J) :=
  if side then SignatureNativeJointRefinementConnector.right (identity over)
  else SignatureNativeJointRefinementConnector.left (identity over)

private theorem reverse_over {d : Nat} (path : E.At (d+1)) (base : J.At d)
    (held : over.apply path = J.restrict base CubeSub.weaken) :
    over.apply (E.restrict path (reverseLineSub d)) = J.restrict base CubeSub.weaken := by
  rw [← over.natural, held, J.compose, reverseLine_weaken]

private def turn : Map (Total over) (Total over) where
  apply p := ⟨(E.restrict p.val.2 (CubeSub.close true), E.restrict p.val.2 (reverseLineSub _)),
    Subtype.ext (Prod.ext (restrict_reverseLine_close E p.val.2 false)
      ((reverse_over over p.val.2 (over.apply p.val.1) (congrArg (fun v => v.val.2) p.property)).trans
        (congrArg (fun q => J.restrict q CubeSub.weaken) ((evaluate over true).over p).symm)))⟩
  natural p sub := Subtype.ext (Prod.ext
    (Box.end_restrict p.val.2 sub true) (restrict_reverseLine_lift E p.val.2 sub))

private theorem turn_upper (p : (Total over).At d) :
    (evaluate over true).value.apply ((turn over).apply p) = (evaluate over false).value.apply p :=
  (restrict_reverseLine_close E p.val.2 true).trans (congrArg (fun v => v.val.1) p.property)

private theorem turn_twice (p : (Total over).At d) : (turn over).apply ((turn over).apply p) = p :=
  Subtype.ext (Prod.ext (turn_upper over p) (restrict_reverseLine_twice E p.val.2))

/-- The actual stationary path evaluations both have uniform lifts. -/
def uniform (kan : Kan Cofibrations.original over) (side : Bool) :
    UniformFillers (over := (evaluate over side).value) Cofibrations.original := by
  cases side
  · exact SignatureNativeJointRefinementConnector.left_uniform (identity over) kan
  · refine UniformFillers.retract (larger := (evaluate over false).value)
      { intoDomain := turn over
        backDomain := turn over
        intoBase := Map.identityMap E
        backBase := Map.identityMap E
        intoSquare _ := rfl
        backSquare := turn_upper over
        domainCancel := turn_twice over
        baseCancel _ := rfl } ?_
    exact SignatureNativeJointRefinementConnector.left_uniform (identity over) kan

theorem small (given : Small.{u} E) : Small.{u} (Total over) := apexSmall (identity over) given given

variable (outside : Map J Q)

abbrev project : Map (Total over) Q := (parameter over).thenMap outside

/-- The same chosen operations on the joint display and the exterior parameter. -/
def kan (jointKan : Kan Cofibrations.original over) (baseKan : Kan Cofibrations.original outside) :
    Kan Cofibrations.original (project over outside) :=
  SignatureNativeJointRefinementConnector.totalKan (FamilyMap.identityFamily outside) (identity over) jointKan jointKan baseKan

def exterior (side : Bool) : FamilyMap (project over outside) (over.thenMap outside) (Map.identityMap Q) :=
  DependentSum.changeFamily (FamilyMap.identityFamily outside) (evaluate over side)

variable {N : Context.{u}} (start : Map N E) (line : RelativeMapHomotopy (start.thenMap over) over)
  (starts : (line.atEnd false).value = start)

/-- Keep the given line itself, with its given lower point, in the stationary path object. -/
def name : Map N (Total over) := SignatureNativeJointRefinementConnector.connectorName (identity over) start line starts

theorem name_evaluate (side : Bool) : (name over start line starts).thenMap (evaluate over side).value = (line.atEnd side).value := by
  cases side
  · exact starts.symm
  · rfl

end
end NatCubical.Glue.Sections.SignatureNativeStationaryJointPath
