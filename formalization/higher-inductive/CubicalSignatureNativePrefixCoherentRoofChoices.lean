import CubicalSignatureNativePrefixGuardedEndpointRoofRectification
import CubicalSignatureNativeGuardedCellCornerKan
import CubicalSignatureNativeRightPathDeformation
import CubicalSignatureNativeCodeLineGeometry

namespace NatCubical.Glue.Sections.SignatureNativePrefixCoherentRoofChoices

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureAlgebraMapCubes (Parameters time forget)
open SignatureNativeCodeLinePullbacks (nameLine endpointMap nameLine_endpoint)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixGuardedEndpoints (Rule Model EarlierRoof GuardedRoof forgetRoof Choices JointTarget leftTarget legMap legRequest leg_wall
  jointMap jointRequest joint_wall LeftCap RightWitness jointLine zeroChoice strictFibre)
open SignatureNativeGuardedCellCorners (Goal corner fixedRequest fixedChoices precompose onePoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)
open BrownMappingPathFibration (pullbackKan)
open BrownMappingPaths (paths applyPaths endpoint)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {D : Shape old.paths} {entry : Endpoint D} {motion : Motions entry}
  {rule : Rule entry motion} (source target : Model rule) (roof : EarlierRoof source target)

private abbrev face := rule.originalArity.face roof.apex
private abbrev leftMatching := legMap source roof.left
private abbrev jointMatching := jointMap source target roof
private abbrev guard := rule.boundary.map roof.apex

private def leftPart : Map (JointTarget source target roof) (leftTarget source target roof) :=
  ⟨fun value => value.val.1, fun _ _ => rfl⟩

/-- Forget only the right request. The complete left request and the
    prescribed guard datum are retained. -/
def forgetRight : Map (Goal (face source target roof) (jointMatching source target roof))
    (Goal (face source target roof) (leftMatching source target roof)) where
  apply value := ⟨(value.val.1.thenMap (leftPart source target roof), value.val.2),
    congrArg (fun read => read.thenMap (leftPart source target roof)) value.property⟩
  natural _ _ := Subtype.ext rfl

private abbrev leftCondition := fixedRequest (face source target roof) (leftMatching source target roof)
  (legRequest source roof.left) (guard source target roof) (leg_wall source roof.left)

private abbrev jointCondition := fixedRequest (face source target roof) (jointMatching source target roof)
  (jointRequest source target roof) (guard source target roof) (joint_wall source target roof)

abbrev LeftChoices := fixedChoices (face source target roof) (leftMatching source target roof)
  (legRequest source roof.left) (guard source target roof) (leg_wall source roof.left)

/-- Right requests over this specific old roof, with stationary checked
    left data and the original guard on the actual old arity. -/
abbrev RightRequests :=
  (forgetRight source target roof).pullback (leftCondition source target roof)

private abbrev readJoint := (forgetRight source target roof).pullbackForget (leftCondition source target roof)

def targetRequest : Map onePoint.{u+1} (RightRequests source target roof) where
  apply point := ⟨(point, (jointCondition source target roof).apply point), Subtype.ext rfl⟩
  natural _ _ := Subtype.ext rfl

/-- Read the actual right matching datum of a left-strict value. -/
def rightMap : Map (LeftChoices source target roof) (RightRequests source target roof) where
  apply choice := ⟨(choice.val.1, (corner (face source target roof) (jointMatching source target roof)).apply choice.val.2),
    choice.property⟩
  natural _ _ := Subtype.ext rfl

private abbrev literal := (corner (face source target roof) (jointMatching source target roof)).pullback
  (readJoint source target roof)

/-- The right map is the actual guarded joint corner pulled to fixed
    left requests, with both coordinates of the corner retained. -/
def rightIso : Iso (LeftChoices source target roof) (literal source target roof) where
  forward := ⟨fun choice => ⟨((rightMap source target roof).apply choice, choice.val.2), rfl⟩, fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point => ⟨(point.val.1.val.1, point.val.2),
    (congrArg (forgetRight source target roof).apply point.property).trans point.val.1.property⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward _ := rfl
  forward_backward point := Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl point.property)) rfl)

theorem rightIso_projection :
    (rightIso source target roof).over (rightMap source target roof) =
      (corner (face source target roof) (jointMatching source target roof)).pullbackProjection (readJoint source target roof) :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext rfl point.property)

def rightKan (chosen : Kan Cofibrations.original (jointMatching source target roof)) :
    Kan Cofibrations.original (rightMap source target roof) :=
  (rightIso source target roof).readKan (rightMap source target roof)
    ((rightIso_projection source target roof).symm ▸
      pullbackKan (corner (face source target roof) (jointMatching source target roof))
        (readJoint source target roof) (SignatureNativeGuardedCellCornerKan.kan _ _ chosen))

abbrev Coherent := SignatureNativeRightPathDeformation.coherent (rightMap source target roof) (targetRequest source target roof)

/-- The strict fibre is exactly the previously verified joint guarded
    choices, at every rank and over the same original earlier roof. -/
def strictIso : Iso (SignatureNativeRightPathDeformation.strict (rightMap source target roof) (targetRequest source target roof))
    (Choices source target roof) where
  forward := ⟨fun point => ⟨(point.val.1, point.val.2.val.2), congrArg (fun request => request.val.2) point.property⟩,
    fun _ _ => Subtype.ext rfl⟩
  backward := ⟨fun point =>
    let kept : (LeftChoices source target roof).At _ := ⟨point.val,
      (congrArg (forgetRight source target roof).apply point.property)⟩
    ⟨(point.val.1, kept), Subtype.ext (Prod.ext rfl point.property)⟩, fun _ _ => Subtype.ext rfl⟩
  backward_forward point := Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext (congrArg (fun request => request.val.1) point.property).symm rfl)))
  forward_backward _ := rfl

def includeStrict : Map (Choices source target roof) (Coherent source target roof) :=
  (strictIso source target roof).backward.thenMap
    (SignatureNativeRightPathDeformation.embed (rightMap source target roof) (targetRequest source target roof))


section Zero

variable (cap : LeftCap roof) (reading : RightWitness roof cap)

private abbrev S := rule.input.space roof.apex
private abbrev J := JointTarget source target roof
private abbrev F := face source target roof
private abbrev leftGoal := leftCondition source target roof
private abbrev jointGoal := jointCondition source target roof

private theorem cap_reads :
    cap.value.thenMap (leftMatching source target roof) = legRequest source roof.left :=
  Map.equal_of_apply_eq fun point => Subtype.ext (Prod.ext
    (congrArg (fun chart => chart.apply point) cap.left)
    (congrArg (fun chart => chart.apply point) cap.index))

private def capZero : (LeftChoices source target roof).At 0 :=
  (zeroChoice (F source target roof) (leftMatching source target roof) (legRequest source roof.left)
    (guard source target roof) (leg_wall source roof.left)).backward
      ⟨cap.value, cap_reads source target roof cap, cap.guard⟩

private def asLine : NamedLine (S source target roof) (J source target roof) where
  value point := (jointLine roof cap reading).apply point
  natural := (jointLine roof cap reading).natural
  endpoint side := (jointLine roof cap reading).thenMap (endpoint (J source target roof) side)
  end_at _ _ := rfl

private abbrev namedRequest := nameLine (asLine source target roof cap reading)

private theorem keepsLeft :
    (namedRequest source target roof cap reading).thenMap (leftPart source target roof) =
      (forget (S source target roof) 1).thenMap (legRequest source roof.left) := by
  apply Map.equal_of_apply_eq
  intro d point
  rcases point with ⟨point, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    let clock := substituteNewest (tick 0)
    let value := (jointLine roof cap reading).apply point
    let L := leftTarget source target roof
    change (leftPart source target roof).apply ((J source target roof).restrict value clock) =
      (legRequest source roof.left).apply point
    exact ((leftPart source target roof).natural value clock).symm.trans
      ((L.compose ((legRequest source roof.left).apply point) CubeSub.weaken clock).trans
        (L.identity ((legRequest source roof.left).apply point)))

private theorem keepsGuard :
    (precompose (inclusion (F source target roof)) (J source target roof)).apply (namedRequest source target roof cap reading) =
      (forget (faceContext (F source target roof)) 1).thenMap ((guard source target roof).thenMap (jointMatching source target roof)) := by
  apply Map.equal_of_apply_eq
  intro d probe
  rcases probe with ⟨point, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    let clock := substituteNewest (tick 0)
    let value := (jointRequest source target roof).apply point.val
    have full : (jointLine roof cap reading).apply point.val = (J source target roof).restrict value CubeSub.weaken :=
      Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext (congrArg (fun chart => chart.apply point) reading.guard) rfl)))
    change (J source target roof).restrict ((jointLine roof cap reading).apply point.val) clock =
      (jointMatching source target roof).apply ((guard source target roof).apply point)
    exact (congrArg (fun cube => (J source target roof).restrict cube clock) full).trans
      (((J source target roof).compose value CubeSub.weaken clock).trans
        (((J source target roof).identity value).trans
          (congrArg (fun map => map.apply point) (joint_wall source target roof)).symm))

private def rightWitness : (RightRequests source target roof).At 1 :=
  ⟨(PUnit.unit, ⟨(namedRequest source target roof cap reading,
    (forget (faceContext (F source target roof)) 1).thenMap (guard source target roof)),
    (keepsGuard source target roof cap reading).symm⟩),
    Subtype.ext (Prod.ext (keepsLeft source target roof cap reading) rfl)⟩

private theorem time_at (S : Context.{u}) (side : Bool) :
    time S (CubeSub.close side : CubeSub 1 0) = (forget S 0).thenMap (endpointMap S side) := by
  apply Map.equal_of_apply_eq
  rintro d ⟨point, tick⟩
  induction tick using Quot.ind with
  | mk tick =>
    change (point, Quot.mk CubeEquivalent ((CubeSub.close side : CubeSub 1 0).thenDo tick)) =
      (point, RelativeMapHomotopy.endPosition side)
    refine Prod.ext rfl (Quot.sound ?_)
    intro axis valuation
    have zero : axis = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ axis.isLt))
    subst axis
    cases side <;> rfl

private theorem named_at (side : Bool) :
    (time (S source target roof) (CubeSub.close side : CubeSub 1 0)).thenMap (namedRequest source target roof cap reading) =
      (forget (S source target roof) 0).thenMap ((asLine source target roof cap reading).endpoint side) :=
  (congrArg (fun map => map.thenMap (namedRequest source target roof cap reading)) (time_at _ side)).trans
    (congrArg (forget (S source target roof) 0).thenMap (nameLine_endpoint (asLine source target roof cap reading) side))

private theorem at_lower :
    (asLine source target roof cap reading).endpoint false = cap.value.thenMap (jointMatching source target roof) := by
  apply Map.equal_of_apply_eq
  intro d point
  have left := (restrict_weaken_close _ ((SignatureNativePrefixGuardedEndpoints.pulledValue source roof.left).apply point) false).trans
    (congrArg (fun map => map.apply point) cap.left).symm
  have right := congrArg (fun map => map.apply point) reading.lower
  have base := (restrict_weaken_close (D.space roof.apex) ((rule.result.map roof.apex).apply point) false).trans
    (congrArg (fun map => map.apply point) cap.index).symm
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left base)) (Subtype.ext (Prod.ext right base)))

private theorem at_upper :
    (asLine source target roof cap reading).endpoint true = jointRequest source target roof := by
  apply Map.equal_of_apply_eq
  intro d point
  have left := restrict_weaken_close _ ((SignatureNativePrefixGuardedEndpoints.pulledValue source roof.left).apply point) true
  have right := congrArg (fun map => map.apply point) reading.upper
  have base := restrict_weaken_close (D.space roof.apex) ((rule.result.map roof.apex).apply point) true
  exact Subtype.ext (Prod.ext (Subtype.ext (Prod.ext left base)) (Subtype.ext (Prod.ext right base)))

/-- The original strict left cap and complete relative right witness
    name a vertex of the actual coherent roof presheaf. No chosen
    rectification or Kan equality is needed to supply this vertex. -/
def ofWitness : (Coherent source target roof).At 0 :=
  ⟨PUnit.unit, capZero source target roof cap, rightWitness source target roof cap reading,
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
      ((named_at source target roof cap reading false).trans
        (congrArg (forget (S source target roof) 0).thenMap (at_lower source target roof cap reading)))
      (congrArg (forget (faceContext (F source target roof)) 0).thenMap cap.guard.symm)))),
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext
      ((named_at source target roof cap reading true).trans
        (congrArg (forget (S source target roof) 0).thenMap (at_upper source target roof cap reading))) rfl)))⟩

end Zero

variable (chosen : Kan Cofibrations.original (jointMatching source target roof))

def rectify : Map (Coherent source target roof) (Choices source target roof) :=
  (SignatureNativeRightPathDeformation.rectify (rightMap source target roof) (targetRequest source target roof)
    (rightKan source target roof chosen)).thenMap (strictIso source target roof).forward

/-- At rank zero the actual rectified choice is a strict guarded roof
    with precisely the specified earlier roof as its projection. -/
def strictifiedRoof (choice : (Coherent source target roof).At 0) : GuardedRoof source target :=
  ((strictFibre source target roof).forward ((rectify source target roof chosen).apply choice)).val

theorem strictifiedRoof_earlier (choice : (Coherent source target roof).At 0) :
    forgetRoof source target (strictifiedRoof source target roof chosen choice) = roof :=
  ((strictFibre source target roof).forward ((rectify source target roof chosen).apply choice)).property

/-- The coherent path deformation retains the original earlier roof. -/
def coherentMotion : Map (Coherent source target roof) (paths (Coherent source target roof)) :=
  SignatureNativeRightPathDeformation.coherentMotion (rightMap source target roof) (targetRequest source target roof)
    (rightKan source target roof chosen)

theorem coherentMotion_lower :
    (coherentMotion source target roof chosen).thenMap (endpoint _ false) = Map.identityMap _ :=
  SignatureNativeRightPathDeformation.coherentMotion_lower _ _ _

theorem coherentMotion_upper :
    (coherentMotion source target roof chosen).thenMap (endpoint _ true) =
      (rectify source target roof chosen).thenMap (includeStrict source target roof) :=
  (SignatureNativeRightPathDeformation.coherentMotion_upper _ _ _).trans
    (Map.equal_of_apply_eq fun point =>
      let strict := (SignatureNativeRightPathDeformation.rectify (rightMap source target roof) (targetRequest source target roof)
        (rightKan source target roof chosen)).apply point
      (congrArg ((SignatureNativeRightPathDeformation.embed (rightMap source target roof) (targetRequest source target roof)).apply)
        ((strictIso source target roof).backward_forward strict)).symm)

def strictMotion : Map (Choices source target roof) (paths (Choices source target roof)) :=
  ((strictIso source target roof).backward.thenMap
    (SignatureNativeRightPathDeformation.strictMotion (rightMap source target roof) (targetRequest source target roof)
      (rightKan source target roof chosen))).thenMap (applyPaths (strictIso source target roof).forward)

theorem strictMotion_lower :
    (strictMotion source target roof chosen).thenMap (endpoint _ false) = Map.identityMap _ := by
  apply Map.equal_of_apply_eq
  intro d point
  let iso := strictIso source target roof
  let motion := SignatureNativeRightPathDeformation.strictMotion (rightMap source target roof) (targetRequest source target roof)
    (rightKan source target roof chosen)
  let lifted := motion.apply (iso.backward.apply point)
  exact (iso.forward.natural lifted (BoundSides.CubeSub.close false)).trans
    ((congrArg iso.forward.apply (congrArg (fun map => map.apply (iso.backward.apply point))
      (SignatureNativeRightPathDeformation.strictMotion_lower _ _ _))).trans (iso.forward_backward point))

theorem strictMotion_upper :
    (strictMotion source target roof chosen).thenMap (endpoint _ true) =
      (includeStrict source target roof).thenMap (rectify source target roof chosen) := by
  apply Map.equal_of_apply_eq
  intro d point
  let iso := strictIso source target roof
  let motion := SignatureNativeRightPathDeformation.strictMotion (rightMap source target roof) (targetRequest source target roof)
    (rightKan source target roof chosen)
  let lifted := motion.apply (iso.backward.apply point)
  exact (iso.forward.natural lifted (BoundSides.CubeSub.close true)).trans
    (congrArg iso.forward.apply (congrArg (fun map => map.apply (iso.backward.apply point))
      (SignatureNativeRightPathDeformation.strictMotion_upper _ _ _)))

end
end NatCubical.Glue.Sections.SignatureNativePrefixCoherentRoofChoices
