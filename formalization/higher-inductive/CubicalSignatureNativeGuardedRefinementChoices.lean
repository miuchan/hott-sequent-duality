import CubicalSignatureNativePrefixCoherentRoofRefinements

namespace NatCubical.Glue.Sections.SignatureNativeGuardedRefinementChoices

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow EarlierRoof GuardedRoof JointTarget jointMap jointRequest joint_wall Choices
  choiceApex zeroClock)
open SignatureNativePrefixCoherentRoofRefinements (requestMap jointFamilyMap)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal precompose fixedRequest choice_whole choice_guard choiceUniform)
open SignatureAlgebraMapCubes (Parameters forget)
open SignatureNativePointedChoiceFilling (Cube)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open BrownDenominators (UniformFillers ContractedFibres)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} {source target : Model rule} {first next : EarlierRoof source target}
  (step : Cocycle.Refinement old.Marked first next)

private abbrev input (roof : EarlierRoof source target) := rule.input.space roof.apex
private abbrev face (roof : EarlierRoof source target) := rule.originalArity.face roof.apex
private abbrev result (roof : EarlierRoof source target) := (entry.family roof.apex).family.total
private abbrev move := (entry.change step.value).value
private abbrev wall (roof : EarlierRoof source target) := rule.boundary.map roof.apex

/-- The relative comparison keeps the entire next result and the exact
    requested left and right endpoints of the earlier roof. -/
abbrev Matching := (requestMap step).pullback (jointMap source target next)

def matching : Map (result first) (Matching step) where
  apply value := ⟨((move step).apply value, (jointMap source target first).apply value), (jointFamilyMap step).over value |>.symm⟩
  natural value sub := Subtype.ext (Prod.ext ((move step).natural value sub) ((jointMap source target first).natural value sub))

private theorem jointRequest_moves : (jointRequest source target first).thenMap (requestMap step) =
    (rule.input.change step.value).thenMap (jointRequest source target next) := by
  apply Map.equal_of_apply_eq
  intro d point
  have index := congrArg (fun map => map.apply point) (rule.result.natural step.value)
  have left := congrArg (fun map => map.apply point)
    ((congrArg (fun f => (rule.input.change f).thenMap source.value) step.left.symm).trans
      (congrArg (fun map => map.thenMap source.value) (rule.input.change_comp step.value next.left)))
  have right := congrArg (fun map => map.apply point)
    ((congrArg (fun f => (rule.input.change f).thenMap target.value) step.right.symm).trans
      (congrArg (fun map => map.thenMap target.value) (rule.input.change_comp step.value next.right)))
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left index)) (Subtype.ext (Prod.ext right index)))

def inputMap (rank : Nat) : Map (Parameters (input first) rank) (Parameters (input next) rank) :=
  ⟨fun point => ((rule.input.change step.value).apply point.1, point.2), fun point sub =>
    Prod.ext ((rule.input.change step.value).natural point.1 sub) rfl⟩

private def guardMap : Map (faceContext (face first)) (faceContext (face next)) := rule.guard.change step.value

private def guardParameterMap (rank : Nat) :
    Map (Parameters (faceContext (face first)) rank) (Parameters (faceContext (face next)) rank) :=
  ⟨fun point => ((guardMap step).apply point.1, point.2), fun point sub => Prod.ext ((guardMap step).natural point.1 sub) rfl⟩

private abbrev nextChoice {rank : Nat} (nextValue : (Choices source target next).At rank) :
    Cube (input next) (result next) rank := nextValue.val.2

private def required {rank : Nat} (nextValue : (Choices source target next).At rank) :
    Map (Parameters (input first) rank) (Matching step) where
  apply point := ⟨((nextChoice nextValue).apply ((inputMap step rank).apply point),
    (jointRequest source target first).apply point.1),
    (congrArg (fun map => map.apply point.1) (jointRequest_moves step)).trans
      (congrArg (fun map => map.apply ((inputMap step rank).apply point))
        (choice_whole (face next) (jointMap source target next) (fixedRequest (face next) (jointMap source target next)
          (jointRequest source target next) (wall next) (SignatureNativePrefixGuardedEndpoints.joint_wall source target next)) nextValue)).symm⟩
  natural point sub := Subtype.ext (Prod.ext
    (((inputMap step rank).thenMap (nextChoice nextValue)).natural point sub)
    ((jointRequest source target first).natural point.1 sub))

private theorem required_guard {rank : Nat} (nextValue : (Choices source target next).At rank) :
    (precompose (inclusion (face first)) (Matching step)).apply (required step nextValue) =
    ((forget (faceContext (face first)) rank).thenMap (wall first)).thenMap (matching step) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · let behind := (guardParameterMap step rank).apply point
    have included : (inputMap step rank).apply (point.1.val, point.2) = (behind.1.val, behind.2) := Prod.ext
      (congrArg (fun map => map.apply point.1) (rule.includeGuard.natural step.value)).symm rfl
    have boundary := choice_guard (face next) (jointMap source target next) (fixedRequest (face next) (jointMap source target next)
      (jointRequest source target next) (wall next) (SignatureNativePrefixGuardedEndpoints.joint_wall source target next)) nextValue
    exact (congrArg (nextChoice nextValue).apply included).trans
      ((congrArg (fun map => map.apply behind) boundary).trans
        (congrArg (fun map => map.apply point.1) (rule.boundary.natural step.value)).symm)
  · exact (congrArg (fun map => map.apply point.1) (SignatureNativePrefixGuardedEndpoints.joint_wall source target first)).symm

def request : Map (Choices source target next) (Goal (face first) (matching step)) where
  apply {rank} nextValue := ⟨(required step nextValue, (forget (faceContext (face first)) rank).thenMap (wall first)),
    (required_guard step nextValue).symm⟩
  natural _ _ := Subtype.ext (Prod.ext rfl rfl)

/-- An actual choice at the receiving roof and a compatible preceding
    choice, with the incoming cubical degree and both full results kept. -/
abbrev ChoicesAlong := SignatureNativeGuardedCellCorners.choices (face first) (matching step) (request step)

abbrev later : Map (ChoicesAlong step) (Choices source target next) :=
  SignatureNativeGuardedCellCorners.choiceProjection (face first) (matching step) (request step)

private abbrev fixed (roof : EarlierRoof source target) :=
  fixedRequest (face roof) (jointMap source target roof) (jointRequest source target roof) (wall roof)
    (SignatureNativePrefixGuardedEndpoints.joint_wall source target roof)

private theorem joint_reads {rank : Nat} (chosen : (ChoicesAlong step).At rank) :
    chosen.val.2.thenMap (jointMap source target first) = (forget (input first) rank).thenMap (jointRequest source target first) :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map : Map (Parameters (input first) rank) (Matching step) => (map.apply point).val.2)
      (choice_whole (face first) (matching step) (request step) chosen)

private theorem guard_reads {rank : Nat} (chosen : (ChoicesAlong step).At rank) :
    (precompose (inclusion (face first)) (result first)).apply chosen.val.2 =
      (forget (faceContext (face first)) rank).thenMap (wall first) :=
  choice_guard (face first) (matching step) (request step) chosen

/-- Keep the actual guarded value over the preceding roof. -/
def earlier : Map (ChoicesAlong step) (Choices source target first) where
  apply chosen := ⟨(PUnit.unit, chosen.val.2), Subtype.ext (Prod.ext (joint_reads step chosen) (guard_reads step chosen))⟩
  natural _ _ := Subtype.ext rfl

theorem reads_refinement {rank : Nat} (chosen : (ChoicesAlong step).At rank) :
    ((earlier step).apply chosen).val.2.thenMap (move step) =
      (inputMap step rank).thenMap ((later step).apply chosen).val.2 :=
  Map.equal_of_apply_eq fun point =>
    congrArg (fun map : Map (Parameters (input first) rank) (Matching step) => (map.apply point).val.1)
      (choice_whole (face first) (matching step) (request step) chosen)

/-- The family of choices is exactly the two actual guarded cubes with
    the literal full refinement equation, with no additional witnesses. -/
abbrev Compatible (rank : Nat) :=
  {pair : (Choices source target first).At rank × (Choices source target next).At rank //
    pair.1.val.2.thenMap (move step) = (inputMap step rank).thenMap pair.2.val.2}

def readCompatible {rank : Nat} (chosen : (ChoicesAlong step).At rank) : Compatible step rank :=
  ⟨((earlier step).apply chosen, (later step).apply chosen), reads_refinement step chosen⟩

def ofCompatible {rank : Nat} (chosen : Compatible step rank) : (ChoicesAlong step).At rank := by
  refine ⟨(chosen.val.2, chosen.val.1.val.2), Subtype.ext (Prod.ext ?_ ?_)⟩
  · apply Map.equal_of_apply_eq
    intro d point
    apply Subtype.ext
    exact Prod.ext (congrArg (fun map => map.apply point) chosen.property)
      (congrArg (fun map => map.apply point) (choice_whole (face first) (jointMap source target first) (fixed first) chosen.val.1))
  · exact choice_guard (face first) (jointMap source target first) (fixed first) chosen.val.1

theorem read_ofCompatible {rank : Nat} (chosen : Compatible step rank) :
    readCompatible step (ofCompatible step chosen) = chosen := by
  apply Subtype.ext
  apply Prod.ext _ rfl
  apply Subtype.ext
  exact Prod.ext (Subsingleton.elim (α := PUnit.{u+2}) _ _) rfl

theorem ofCompatible_read {rank : Nat} (chosen : (ChoicesAlong step).At rank) :
    ofCompatible step (readCompatible step chosen) = chosen := Subtype.ext rfl

private abbrev strictAt {roof : EarlierRoof source target} (chosen : (Choices source target roof).At 0) :=
  ((choiceApex source target roof).forward chosen).strictRoof

/-- At rank zero the comparison reads an actual strict roof refinement
    along the original earlier arrow, including the two roof triangles. -/
def refinementAtZero (chosen : (ChoicesAlong step).At 0) :
    Cocycle.Refinement (D := SignatureNativePrefixGuardedEndpoints.category rule) (fun {_ _} value => old.Marked value.old)
      (strictAt ((earlier step).apply chosen)) (strictAt ((later step).apply chosen)) where
  value := ⟨step.value, congrArg (SignatureNativePrefixGuardedEndpoints.zeroClock (input first)).thenMap
    (reads_refinement step chosen)⟩
  left := Arrow.ext step.left
  right := Arrow.ext step.right

theorem refinementAtZero_reads (chosen : (ChoicesAlong step).At 0) :
    (refinementAtZero step chosen).value.old = step.value := rfl

/-- Contract the refinements' choices while holding the entire later
    result cube fixed, using the literal relative matching operation. -/
def uniform (chosen : UniformFillers (over := matching step) Cofibrations.original) :
    UniformFillers (over := later step) Cofibrations.original :=
  choiceUniform (face first) (matching step) (request step) chosen

def contracted (chosen : UniformFillers (over := matching step) Cofibrations.original) :
    ContractedFibres (later step) := (uniform step chosen).contractedFibres

end
end NatCubical.Glue.Sections.SignatureNativeGuardedRefinementChoices
