import CubicalSignatureNativeTorusSweepMaps
import CubicalSignatureNativeVariableBaseAttachmentLifting

namespace NatCubical.Glue.Sections.SignatureNativeCylinderLeftLifting

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open ConstructorIdentityIntegration (NamedLine)
open SignatureNativePathInputRule (Clock)
open SignatureNativePrefixRelativeMapSpaces (Product tensor)
open SignatureNativePointedChoiceFilling (Cube maps postcompose restrict)
open SignatureNativeVariableBaseAttachmentLifting (transpose evaluate evaluate_transpose)
open SignatureNativeGuardedCellFilling (faceContext inclusion)
open SignatureNativeGuardedCellCorners (Goal corner precompose)
open SignatureNativeTorusSweepMaps (curryTick uncurryTick curry_restrict uncurry_restrict curry_end insertEnd uncurry_curry curry_uncurry)
open SignatureAlgebraMapCubes (Parameters forget time)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers ContractedFibres)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths
  (paths endpoint relativeLower relativeLowerUniform)

universe u

noncomputable section

variable {S Q U V : Context.{u}} (face : CofibrantParameterFace Cofibrations.original S) (over : Map U V)

abbrev walls := tensor (inclusion face) (Map.identityMap Clock.{u})
abbrev atParameter (map : Map S V) := tensor map (Map.identityMap Q)

variable (goal : Map (Product (Product S Clock.{u}) Q) V) (side : Map (Product (Product (faceContext face) Clock.{u}) Q) U)
  (sideOver : side.thenMap over = (atParameter (Q := Q) (walls face)).thenMap goal)

private abbrev wholeCube {d : Nat} (point : Q.At d) := curryTick ((transpose goal).apply point)
private abbrev sideCube {d : Nat} (point : Q.At d) := curryTick ((transpose side).apply point)

include sideOver in
private theorem atCorner {d : Nat} (point : Q.At d) :
    (sideCube face side point).thenMap over = (precompose (inclusion face) V).apply (wholeCube goal point) :=
  congrArg (fun map => curryTick ((transpose map).apply point)) sideOver

private def requests : Map Q (paths (Goal face over)) where
  apply point := ⟨(wholeCube goal point, sideCube face side point), atCorner face over goal side sideOver point⟩
  natural point sub := Subtype.ext (Prod.ext
    ((curry_restrict ((transpose goal).apply point) sub).trans (congrArg curryTick ((transpose goal).natural point sub)))
    ((curry_restrict ((transpose side).apply point) sub).trans (congrArg curryTick ((transpose side).natural point sub))))

private def requestLine : NamedLine Q (Goal face over) where
  value := (requests face over goal side sideOver).apply
  natural := (requests face over goal side sideOver).natural
  endpoint sign := (requests face over goal side sideOver).thenMap (endpoint _ sign)
  end_at _ _ := rfl

variable (sign : Bool) (cap : Map (Product S Q) U)
  (capOver : cap.thenMap over = (atParameter (Q := Q) (insertEnd S sign)).thenMap goal)
  (capFits : (atParameter (Q := Q) (inclusion face)).thenMap cap =
    (atParameter (Q := Q) (insertEnd (faceContext face) sign)).thenMap side)

include capOver capFits in
private theorem cap_packet {d : Nat} (point : Q.At d) :
    (corner face over).apply ((transpose cap).apply point) =
      ((requestLine face over goal side sideOver).endpoint sign).apply point := by
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg (fun map => (transpose map).apply point) capOver).trans
      (curry_end ((transpose goal).apply point) sign).symm
  · exact (congrArg (fun map => (transpose map).apply point) capFits).trans
      (curry_end ((transpose side).apply point) sign).symm

private abbrev End := SignatureNativePathLiftSpans.End (corner face over) (requestLine face over goal side sideOver) sign
private abbrev Lifts := SignatureNativePathLiftSpans.Lifts (corner face over) (requestLine face over goal side sideOver)

private def capName : Map Q (End face over goal side sideOver sign) where
  apply point := ⟨(point, (transpose cap).apply point), cap_packet face over goal side sideOver sign cap capOver capFits point⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((transpose cap).natural point sub))

variable (kan : Kan Cofibrations.original over)

private abbrev endpointRestriction := SignatureNativePathLiftSpans.atEnd (corner face over) (requestLine face over goal side sideOver) sign

private abbrev endUniform : UniformFillers
    (over := endpointRestriction face over goal side sideOver sign) Cofibrations.original :=
  SignatureNativePathLiftSpans.uniform (corner face over) (requestLine face over goal side sideOver)
    (SignatureNativeGuardedCellCornerKan.kan face over kan) sign

/-- A whole extension with all three original boundary prescriptions. -/
structure Extension where
  track : Map (Product (Product S Clock.{u}) Q) U
  base : track.thenMap over = goal
  wall : (atParameter (Q := Q) (walls face)).thenMap track = side
  cap : (atParameter (Q := Q) (insertEnd S sign)).thenMap track = cap

abbrev Lift := {lifted : Map Q (Lifts face over goal side sideOver) //
  lifted.thenMap (endpointRestriction face over goal side sideOver sign) =
    capName face over goal side sideOver sign cap capOver capFits}

variable (lifted : Lift face over goal side sideOver sign cap capOver capFits)

private theorem lift_parameter {d : Nat} (point : Q.At d) : (lifted.val.apply point).val.1 = point :=
  congrArg (fun map => (map.apply point).val.1) lifted.property

private def wholeName : Map Q (maps (Product S Clock.{u}) U) where
  apply point := uncurryTick (lifted.val.apply point).val.2
  natural point sub := (uncurry_restrict _ sub).symm.trans
    (congrArg (fun picked : (Lifts face over goal side sideOver).At _ => uncurryTick picked.val.2)
      (lifted.val.natural point sub))

/-- Read any admissible lift, with the original cap and both side
    prescriptions kept literally. -/
def read : Extension face over goal side sign cap := by
  let name := wholeName face over goal side sideOver sign cap capOver capFits lifted
  let picked := lifted.val
  refine ⟨evaluate name, ?_, ?_, ?_⟩
  · have agrees : name.thenMap (postcompose _ over) = transpose goal := by
      apply Map.equal_of_apply_eq
      intro d point
      exact (congrArg uncurryTick (congrArg (fun value : (Goal face over).At (d+1) => value.val.1)
        (picked.apply point).property)).trans
        ((uncurry_curry ((transpose goal).apply (picked.apply point).val.1)).trans
          (congrArg (transpose goal).apply (lift_parameter face over goal side sideOver sign cap capOver capFits lifted point)))
    exact (congrArg evaluate agrees).trans (evaluate_transpose goal)
  · have agrees : name.thenMap (precompose (walls face) U) = transpose side := by
      apply Map.equal_of_apply_eq
      intro d point
      exact (congrArg uncurryTick (congrArg (fun value : (Goal face over).At (d+1) => value.val.2)
        (picked.apply point).property)).trans
        ((uncurry_curry ((transpose side).apply (picked.apply point).val.1)).trans
          (congrArg (transpose side).apply (lift_parameter face over goal side sideOver sign cap capOver capFits lifted point)))
    exact (congrArg evaluate agrees).trans (evaluate_transpose side)
  · have agrees : name.thenMap (precompose (insertEnd S sign) U) = transpose cap := by
      apply Map.equal_of_apply_eq
      intro d point
      have reads := congrArg (fun move => (move.apply point).val.2) lifted.property
      exact (curry_end (name.apply point) sign).symm.trans
        ((congrArg (fun cube => restrict cube (CubeSub.close sign)) (curry_uncurry (picked.apply point).val.2)).trans reads)
    exact (congrArg evaluate agrees).trans (evaluate_transpose cap)

variable (ext : Extension face over goal side sign cap)

private def sourceLine : Map Q (Lifts face over goal side sideOver) where
  apply point := ⟨(point, curryTick ((transpose ext.track).apply point)),
    Subtype.ext (Prod.ext (congrArg (fun map => curryTick ((transpose map).apply point)) ext.base)
      (congrArg (fun map => curryTick ((transpose map).apply point)) ext.wall))⟩
  natural point sub := Subtype.ext (Prod.ext rfl ((curry_restrict ((transpose ext.track).apply point) sub).trans
    (congrArg curryTick ((transpose ext.track).natural point sub))))

/-- Every actual cylinder extension is an exact lift of the original
    guarded corner path and matches its prescribed signed endpoint. -/
def record : Lift face over goal side sideOver sign cap capOver capFits :=
  ⟨sourceLine face over goal side sideOver sign cap ext, Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl ((curry_end ((transpose ext.track).apply point) sign).trans
      (congrArg (fun map => (transpose map).apply point) ext.cap)))⟩

theorem read_record :
    read face over goal side sideOver sign cap capOver capFits
      (record face over goal side sideOver sign cap capOver capFits ext) = ext := by
  have names : wholeName face over goal side sideOver sign cap capOver capFits
      (record face over goal side sideOver sign cap capOver capFits ext) = transpose ext.track :=
    Map.equal_of_apply_eq fun point => uncurry_curry ((transpose ext.track).apply point)
  cases ext
  change Extension.mk (evaluate _) _ _ _ = Extension.mk _ _ _ _
  congr 1
  exact (congrArg evaluate names).trans (evaluate_transpose _)

theorem record_read :
    record face over goal side sideOver sign cap capOver capFits
      (read face over goal side sideOver sign cap capOver capFits lifted) = lifted := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  apply Prod.ext
  · exact (lift_parameter face over goal side sideOver sign cap capOver capFits lifted point).symm
  · let name := wholeName face over goal side sideOver sign cap capOver capFits lifted
    change curryTick ((transpose (evaluate name)).apply point) = (lifted.val.apply point).val.2
    exact (congrArg (fun result => curryTick (result.apply point))
      (SignatureNativeVariableBaseAttachmentLifting.transpose_evaluate name)).trans
      (curry_uncurry (lifted.val.apply point).val.2)

open SignatureNativeGuardedCellCorners (onePoint)

private def constantCap : Map onePoint.{u+1} (maps Q (End face over goal side sideOver sign)) where
  apply {d} _ := (forget Q d).thenMap (capName face over goal side sideOver sign cap capOver capFits)
  natural _ _ := rfl

/-- Cubes of all cylinder extensions over the constant prescribed data. -/
abbrev Choices := (postcompose Q (endpointRestriction face over goal side sideOver sign)).pullback
  (constantCap face over goal side sideOver sign cap capOver capFits)

abbrev choiceProjection := (postcompose Q (endpointRestriction face over goal side sideOver sign)).pullbackProjection
  (constantCap face over goal side sideOver sign cap capOver capFits)

/-- Every original strict lift gives a constant cube in the full
    choice space, keeping its whole caps and walls. -/
def constantChoice (d : Nat) : (Choices face over goal side sideOver sign cap capOver capFits).At d :=
  ⟨(PUnit.unit, (forget Q d).thenMap lifted.val), congrArg (forget Q d).thenMap lifted.property⟩

def constantExtension (d : Nat) : (Choices face over goal side sideOver sign cap capOver capFits).At d :=
  constantChoice face over goal side sideOver sign cap capOver capFits
    (record face over goal side sideOver sign cap capOver capFits ext) d

private def zeroParameter : Map Q (Parameters Q 0) where
  apply point := (point, Quot.mk _ Fin.elim0)
  natural _ _sub := Prod.ext rfl (congrArg (Quot.mk _) (funext fun i => Fin.elim0 i))

def vertex (cube : (Choices face over goal side sideOver sign cap capOver capFits).At 0) :
    Lift face over goal side sideOver sign cap capOver capFits :=
  ⟨zeroParameter.thenMap cube.val.2, congrArg zeroParameter.thenMap cube.property⟩

theorem vertex_constant :
    vertex face over goal side sideOver sign cap capOver capFits
      (constantChoice face over goal side sideOver sign cap capOver capFits lifted 0) = lifted := rfl

theorem constant_vertex (cube : (Choices face over goal side sideOver sign cap capOver capFits).At 0) :
    constantChoice face over goal side sideOver sign cap capOver capFits
      (vertex face over goal side sideOver sign cap capOver capFits cube) 0 = cube := by
  apply Subtype.ext
  have same : @Eq PUnit.{u+2} PUnit.unit cube.val.1 := Subsingleton.elim _ _
  refine Prod.ext same ?_
  apply Map.equal_of_apply_eq
  rintro d ⟨point, tick⟩
  induction tick using Quot.ind with
  | mk probe =>
    exact congrArg cube.val.2.apply (Prod.ext rfl (congrArg (Quot.mk _) (funext fun i => i.elim0)))

theorem read_vertex_constant :
    read face over goal side sideOver sign cap capOver capFits
      (vertex face over goal side sideOver sign cap capOver capFits
        (constantExtension face over goal side sideOver sign cap capOver capFits ext 0)) = ext :=
  read_record face over goal side sideOver sign cap capOver capFits ext

section Cubes

private abbrev expanded {A D : Context.{u}} (d : Nat) (named : Map (Product A Q) D) : Map (Product A (Parameters Q d)) D :=
  (tensor (Map.identityMap A) (forget Q d)).thenMap named

variable {d : Nat} (cube : (Choices face over goal side sideOver sign cap capOver capFits).At d)

private def cubicalName : Map (Parameters Q d) (maps (Product S Clock.{u}) U) where
  apply point := uncurryTick (cube.val.2.apply point).val.2
  natural point sub := (uncurry_restrict _ sub).symm.trans
    (congrArg (fun picked : (Lifts face over goal side sideOver).At _ => uncurryTick picked.val.2)
      (cube.val.2.natural point sub))

private theorem cube_parameter {e : Nat} (point : (Parameters Q d).At e) :
    (cube.val.2.apply point).val.1 = point.1 :=
  congrArg (fun map => (map.apply point).val.1) cube.property

private theorem expand_read {A D : Context.{u}} {rank : Nat} (named : Map (Product A Q) D)
    (point : (Product A (Parameters Q d)).At rank) :
    ((transpose named).apply point.2.1).apply (point.1, genericCube rank) =
      (expanded d named).apply point :=
  congrArg (fun map => map.apply (point.1, point.2.1)) (evaluate_transpose named)

/-- Read a cube as one whole extension with the exterior cube
    kept in the parameter. The cap, walls and target are constant
    in those parameters. -/
def readCube : Extension face over (expanded d goal) (expanded d side) sign (expanded d cap) := by
  let name := cubicalName face over goal side sideOver sign cap capOver capFits cube
  refine ⟨evaluate name, ?_, ?_, ?_⟩
  · apply Map.equal_of_apply_eq
    intro e probe
    let retained := cube.val.2.apply probe.2
    have word : (name.apply probe.2).thenMap over = (transpose goal).apply probe.2.1 :=
      (congrArg uncurryTick (congrArg (fun data : (Goal face over).At (e+1) => data.val.1)
        retained.property)).trans ((uncurry_curry _).trans
          (congrArg (transpose goal).apply (cube_parameter face over goal side sideOver sign cap capOver capFits cube probe.2)))
    exact (congrArg (fun map => map.apply (probe.1, genericCube e)) word).trans (expand_read goal probe)
  · apply Map.equal_of_apply_eq
    intro e probe
    let retained := cube.val.2.apply probe.2
    have word : (precompose (walls face) U).apply (name.apply probe.2) = (transpose side).apply probe.2.1 :=
      (congrArg uncurryTick (congrArg (fun data : (Goal face over).At (e+1) => data.val.2)
        retained.property)).trans ((uncurry_curry _).trans
          (congrArg (transpose side).apply (cube_parameter face over goal side sideOver sign cap capOver capFits cube probe.2)))
    exact (congrArg (fun map => map.apply (probe.1, genericCube e)) word).trans (expand_read side probe)
  · apply Map.equal_of_apply_eq
    intro e probe
    let retained := cube.val.2.apply probe.2
    have exactCap := congrArg (fun map => (map.apply probe.2).val.2) cube.property
    have word : (precompose (insertEnd S sign) U).apply (name.apply probe.2) = (transpose cap).apply probe.2.1 :=
      (curry_end (name.apply probe.2) sign).symm.trans
        ((congrArg (fun chunk => restrict chunk (CubeSub.close sign)) (curry_uncurry retained.val.2)).trans exactCap)
    exact (congrArg (fun map => map.apply (probe.1, genericCube e)) word).trans (expand_read cap probe)

theorem readCube_restrict {e : Nat} (sub : CubeSub d e) :
    (tensor (Map.identityMap (Product S Clock.{u})) (time Q sub)).thenMap
      (readCube face over goal side sideOver sign cap capOver capFits cube).track =
    (readCube face over goal side sideOver sign cap capOver capFits
      ((Choices face over goal side sideOver sign cap capOver capFits).restrict cube sub)).track :=
  rfl

end Cubes

/-- Every cubical boundary of choices extends with precisely the same
    target data, walls and signed cap. -/
def choicesUniform : UniformFillers
    (over := choiceProjection face over goal side sideOver sign cap capOver capFits) Cofibrations.original :=
  (SignatureNativePointedChoiceFilling.postcomposeUniform Q _ (endUniform face over goal side sideOver sign kan)).pullback
    (constantCap face over goal side sideOver sign cap capOver capFits)

abbrev choicesContracted := (choicesUniform face over goal side sideOver sign cap capOver capFits kan).contractedFibres

section DependentChoices

/-- A cylinder problem with a varying whole target, moving walls, and
    a fixed lift at the lower end, before exterior parameters are added. -/
abbrev Problems := (endpoint (Goal face over) false).pullback (corner face over)

abbrev problemProjection := relativeLower (corner face over)

variable (lowerOver : cap.thenMap over = (atParameter (Q := Q) (insertEnd S false)).thenMap goal)
  (lowerFits : (atParameter (Q := Q) (inclusion face)).thenMap cap =
    (atParameter (Q := Q) (insertEnd (faceContext face) false)).thenMap side)

def problem : Map Q (Problems face over) where
  apply point := ⟨((transpose cap).apply point, (requests face over goal side sideOver).apply point),
    (cap_packet face over goal side sideOver false cap lowerOver lowerFits point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((transpose cap).natural point sub)
    ((requests face over goal side sideOver).natural point sub))

variable {nextGoal : Map (Product (Product S Clock.{u}) Q) V}
  {nextSide : Map (Product (Product (faceContext face) Clock.{u}) Q) U}
  {nextCap : Map (Product S Q) U}

theorem problem_congr (sameGoal : goal = nextGoal) (sameSide : side = nextSide) (sameCap : cap = nextCap)
    (nextOver : nextSide.thenMap over = (atParameter (Q := Q) (walls face)).thenMap nextGoal)
    (nextLower : nextCap.thenMap over = (atParameter (Q := Q) (insertEnd S false)).thenMap nextGoal)
    (nextFits : (atParameter (Q := Q) (inclusion face)).thenMap nextCap =
      (atParameter (Q := Q) (insertEnd (faceContext face) false)).thenMap nextSide) :
    problem face over goal side sideOver cap lowerOver lowerFits =
    problem face over nextGoal nextSide nextOver nextCap nextLower nextFits := by
  cases sameGoal
  cases sameSide
  cases sameCap
  rfl

variable (full : Map Q (paths (maps S U)))
  (exactProblem : full.thenMap (problemProjection face over) =
    problem face over goal side sideOver cap lowerOver lowerFits)

private def fullPath : Map Q (Lifts face over goal side sideOver) where
  apply point := ⟨(point, full.apply point), congrArg (fun move => (move.apply point).val.2) exactProblem⟩
  natural point sub := Subtype.ext (Prod.ext rfl (full.natural point sub))

private def fullLift : Lift face over goal side sideOver false cap lowerOver lowerFits :=
  ⟨fullPath face over goal side sideOver cap lowerOver lowerFits full exactProblem, Map.equal_of_apply_eq fun point =>
    Subtype.ext (Prod.ext rfl (congrArg (fun move => (move.apply point).val.1) exactProblem))⟩

/-- Decode a lift of a varying problem into an actual whole extension. -/
def readProblem : Extension face over goal side false cap :=
  read face over goal side sideOver false cap lowerOver lowerFits
    (fullLift face over goal side sideOver cap lowerOver lowerFits full exactProblem)

private theorem transpose_change {A T B : Context.{u}} (map : Map (Product A Q) B) (change : Map T Q) :
    transpose ((tensor (Map.identityMap A) change).thenMap map) = change.thenMap (transpose map) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Map.equal_of_apply_eq
  intro e probe
  exact congrArg (fun parameter => map.apply (probe.1, parameter))
    (congrArg (fun name => name.apply probe.2) (nameMap_natural change point))

variable {T : Context.{u}} (parameter : Map T Q)

private abbrev changeAlong {A B : Context.{u}} (map : Map (Product A Q) B) :=
  (tensor (Map.identityMap A) parameter).thenMap map

include sideOver in
private theorem changedSideOver :
    (changeAlong parameter side).thenMap over =
      (atParameter (Q := T) (walls face)).thenMap (changeAlong parameter goal) :=
  congrArg (tensor (Map.identityMap (Product (faceContext face) Clock.{u})) parameter).thenMap sideOver

include lowerOver in
private theorem changedLowerOver :
    (changeAlong parameter cap).thenMap over =
      (atParameter (Q := T) (insertEnd S false)).thenMap (changeAlong parameter goal) :=
  congrArg (tensor (Map.identityMap S) parameter).thenMap lowerOver

include lowerFits in
private theorem changedFits :
    (atParameter (Q := T) (inclusion face)).thenMap (changeAlong parameter cap) =
      (atParameter (Q := T) (insertEnd (faceContext face) false)).thenMap (changeAlong parameter side) :=
  congrArg (tensor (Map.identityMap (faceContext face)) parameter).thenMap lowerFits

theorem problem_change :
    problem face over (changeAlong parameter goal) (changeAlong parameter side)
      (changedSideOver face over goal side sideOver parameter) (changeAlong parameter cap)
      (changedLowerOver over goal cap lowerOver parameter) (changedFits face side cap lowerFits parameter) =
    parameter.thenMap (problem face over goal side sideOver cap lowerOver lowerFits) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply Subtype.ext
  refine Prod.ext (congrArg (fun move => move.apply point) (transpose_change cap parameter)) ?_
  apply Subtype.ext
  exact Prod.ext (congrArg (fun move : Map T (maps (Product S Clock.{u}) V) =>
    curryTick (move.apply point)) (transpose_change goal parameter))
    (congrArg (fun move : Map T (maps (Product (faceContext face) Clock.{u}) U) =>
      curryTick (move.apply point)) (transpose_change side parameter))

variable {B : Context.{u}} (requestsByParameter : Map B (maps Q (Problems face over)))

/-- All cylinders over a cubically varying family of whole requests. -/
abbrev DependentChoices :=
  (postcompose Q (problemProjection face over)).pullback requestsByParameter

abbrev dependentProjection :=
  (postcompose Q (problemProjection face over)).pullbackProjection requestsByParameter

/-- A prescribed exterior boundary can be filled even while the whole
    cylinder problem is varying over the exterior cube. -/
def dependentUniform :
    UniformFillers (over := dependentProjection face over requestsByParameter) Cofibrations.original :=
  (SignatureNativePointedChoiceFilling.postcomposeUniform Q _ (relativeLowerUniform
    (corner face over) (SignatureNativeGuardedCellCornerKan.kan face over kan))).pullback requestsByParameter

end DependentChoices

include sideOver capOver capFits kan in
/-- Extend an entire cylinder under its original side faces and either
    signed cap, with the whole varying target and parameters prescribed. -/
theorem extend : ∃ chosen : Map (Product (Product S Clock.{u}) Q) U,
    chosen.thenMap over = goal ∧ (atParameter (Q := Q) (walls face)).thenMap chosen = side ∧
      (atParameter (Q := Q) (insertEnd S sign)).thenMap chosen = cap := by
  let contracted := (endUniform face over goal side sideOver sign kan).contractedFibres
  let name := capName face over goal side sideOver sign cap capOver capFits
  let lifted : Lift face over goal side sideOver sign cap capOver capFits :=
    ⟨name.thenMap contracted.centre, Map.equal_of_apply_eq fun p => contracted.sectionAt (name.apply p)⟩
  let ext := read face over goal side sideOver sign cap capOver capFits lifted
  exact ⟨ext.track, ext.base, ext.wall, ext.cap⟩

end
end NatCubical.Glue.Sections.SignatureNativeCylinderLeftLifting
