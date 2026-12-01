import CubicalLexicalDirectAliasPeaks

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall KanPremises fullWallTarget kanFullFace upperWallCut upperWallFrame)
open DependentPaths (Ambient endpointSite genericSite generic_specialize)
open Russell.UATransport (intervalProduct)
open SimpleFunctions (ReductionJoin)

/-- A checked built ascription exposes the actual operand and conversion
at its literal expected formation. -/
theorem Derives.ascribed_operand {context : Presheaf.{0}} {scope : Telescope context count}
    {decls : VariableDeclarations scope} {host : Host} {written : Expr .formation count scope.dimensionCount}
    {goal : ExpectedType context} {metadata : Option (ExpectedType.StandardPathHead goal)}
    (formed : Forms host scope decls written ⟨goal, metadata⟩)
    {body : CutSource scope decls} {result : SurfaceReading scope}
    (accepted : Derives host (.ascribeBuilt written body) result) :
    ∃ (read : SurfaceReading scope) (selected : SurfaceAt scope goal.form),
      Derives host body read ∧ read.coerce host.lexical.conversions goal.form = some selected := by
  have equation := accepted.accepts
  rw [eliminate, formed.accepts] at equation
  simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at equation
  obtain ⟨read, input, selected, chosen, _⟩ := equation
  exact ⟨read, selected, eliminate_reflects host body read input, chosen⟩

private theorem choose_annotation (base : RootRelation) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {host : Host} {rank : FormationRank}
    {left right : Expr .formation count scope.dimensionCount} {goal : ExpectedType context}
    {leftPath rightPath : Option (ExpectedType.StandardPathHead goal)}
    (first : Forms host scope decls left ⟨goal, leftPath⟩)
    (second : Forms host scope decls right ⟨goal, rightPath⟩)
    {body : CutSource scope decls} {original : SurfaceReading scope} {chosen : SurfaceAt scope goal.form}
    (operand : Derives host body original)
    (converted : original.coerce host.lexical.conversions goal.form = some chosen)
    (injective : rank left = rank right → left = right) :
    ∃ (common : Expr .formation count scope.dimensionCount), (∃ path, Forms host scope decls common ⟨goal, path⟩) ∧
      ContextSteps (withAscriptionAliases base host rank) (.ascribeBuilt left body) (.ascribeBuilt common body) ∧
      ContextSteps (withAscriptionAliases base host rank) (.ascribeBuilt right body) (.ascribeBuilt common body) := by
  rcases Nat.lt_trichotomy (rank left) (rank right) with smaller | equal | larger
  · exact ⟨left, ⟨_, first⟩, .refl _, .single (.root (.inr (.changeType second first operand converted smaller)))⟩
  · cases injective equal
    exact ⟨left, ⟨_, first⟩, .refl _, .refl _⟩
  · exact ⟨right, ⟨_, second⟩, .single (.root (.inr (.changeType first second operand converted larger))), .refl _⟩

/-- The canonical written face presentations of two everywhere-active
rows are literally equal, even when their table indices differ. -/
theorem fullWall_guards_eq {context : Presheaf.{0}} {scope : Telescope context count}
    {left right : WrittenFace scope} (fullLeft : FullWall left) (fullRight : FullWall right) :
    left = right :=
  (WrittenFace.reflect_interpret left).symm.trans
    ((congrArg (WrittenFace.reflect scope)
      (ExteriorReadback.same_of_holds (fun site => ⟨fun _ => fullRight site, fun _ => fullLeft site⟩))).trans
      (WrittenFace.reflect_interpret right))

/-- For any two full rows the outer Kan reductions join once the
checked wall terms join. The canonical face equality identifies
their exact face scopes and written upper cuts. The final ascriptions
can use different codes, using the rechecked cut at the common wall. -/
theorem fullWallTargets_join_of_lines (base : RootRelation) {context : Presheaf.{0}}
    {scope : Telescope context count} {decls : VariableDeclarations scope} {host : Host} {rank : FormationRank}
    (sound : RootSound base host)
    {leftFace rightFace : WrittenFace scope} (fullLeft : FullWall leftFace) (fullRight : FullWall rightFace)
    {leftWall : CutSource (.dimension (.face scope leftFace.interpret.face))
      (decls.faceExtension leftFace.interpret.face).dimensionExtension}
    {rightWall : CutSource (.dimension (.face scope rightFace.interpret.face))
      (decls.faceExtension rightFace.interpret.face).dimensionExtension}
    {leftType rightType : Expr .formation count (scope.dimensionCount + 1)}
    {leftUpper rightUpper : Expr .formation count scope.dimensionCount}
    {goal : ExpectedType context} {leftPath rightPath : Option (ExpectedType.StandardPathHead goal)}
    (leftAt : Forms host scope decls leftUpper ⟨goal, leftPath⟩)
    (rightAt : Forms host scope decls rightUpper ⟨goal, rightPath⟩)
    (injective : rank leftUpper = rank rightUpper → leftUpper = rightUpper)
    {read : SurfaceReading scope}
    (accepted : Derives host (fullWallTarget leftFace fullLeft leftWall leftType leftUpper) read)
    (wallJoin : ∀ same : rightFace = leftFace, ReductionJoin (ContextStep (withAscriptionAliases base host rank))
      (.ascribeBuilt leftType leftWall)
      (same ▸ (.ascribeBuilt rightType rightWall :
        CutSource (.dimension (.face scope rightFace.interpret.face))
          (decls.faceExtension rightFace.interpret.face).dimensionExtension))) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank))
      (fullWallTarget leftFace fullLeft leftWall leftType leftUpper)
      (fullWallTarget rightFace fullRight rightWall rightType rightUpper) := by
  have sameFace := fullWall_guards_eq fullLeft fullRight
  subst rightFace
  obtain ⟨wall, toWallLeft, toWallRight⟩ := wallJoin rfl
  let cut := upperWallCut decls leftFace fullLeft
  let child : CutSource scope decls := .cut cut wall
  have firstMove : ContextSteps (withAscriptionAliases base host rank)
      (fullWallTarget leftFace fullLeft leftWall leftType leftUpper) (.ascribeBuilt leftUpper child) :=
    toWallLeft.lift (fun term => CutSource.ascribeBuilt leftUpper (.cut cut term))
      (fun move => .single (ContextStep.ascribeBuilt leftUpper (ContextStep.cut cut move)))
  have nextMove : ContextSteps (withAscriptionAliases base host rank)
      (fullWallTarget leftFace fullRight rightWall rightType rightUpper) (.ascribeBuilt rightUpper child) :=
    toWallRight.lift (fun term => CutSource.ascribeBuilt rightUpper (.cut cut term))
      (fun move => .single (ContextStep.ascribeBuilt rightUpper (ContextStep.cut cut move)))
  obtain ⟨_, moved, _⟩ := (firstMove.toEquality (withAscriptionAliases_sound rank sound)).transport accepted
  obtain ⟨_, _, operand, chosen⟩ := Derives.ascribed_operand leftAt moved
  obtain ⟨common, upperLeft, upperRight⟩ :=
    ascriptions_join_of_separated_key base host rank leftAt rightAt operand chosen injective
  exact ⟨common, firstMove.trans upperLeft, nextMove.trans upperRight⟩

private theorem line_sections_heq {context : Presheaf.{0}} {family : Ambient context}
    {left right : DependentKan.Exterior context} (same : left = right)
    (first : Section (family.reindex left.includeInterval))
    (next : Section (family.reindex right.includeInterval))
    (agreement : ∀ {d} (site : context.At d) (onLeft : left.face.holds site) (onRight : right.face.holds site),
      DependentKan.sideLine left first ⟨site, onLeft⟩ =
      DependentKan.sideLine right next ⟨site, onRight⟩) : HEq first next := by
  subst right
  apply heq_of_eq
  apply section_eq_of_member
  apply Map.equal_of_apply_eq
  intro d point
  obtain ⟨site, position⟩ := point
  induction position using Quot.ind with
  | mk written =>
    have samePosition : DependentPaths.coordinate (written 0) = Quot.mk CubeEquivalent written :=
      Quot.sound fun i _ => by
        have only : i = 0 := Subsingleton.elim _ _
        subst i
        rfl
    have specialize : (intervalProduct left.face.context).restrict (genericSite left.face.context site)
        (FibreAxes.specialize (written 0)) = (site, Quot.mk CubeEquivalent written) :=
      (generic_specialize left.face.context site (written 0)).trans (congrArg (fun value => (site, value)) samePosition)
    have projectFirst := (DependentKan.sideMember left first).natural
      (genericSite left.face.context site) (FibreAxes.specialize (written 0))
    have projectNext := (DependentKan.sideMember left next).natural
      (genericSite left.face.context site) (FibreAxes.specialize (written 0))
    rw [specialize] at projectFirst projectNext
    apply (family.family.reindexLift left.includeInterval).ext
    · exact (first.indexed _).trans (next.indexed _).symm
    · exact projectFirst.symm.trans
        ((congrArg (fun line => family.family.total.restrict line (FibreAxes.specialize (written 0)))
          (agreement site.val site.property site.property)).trans projectNext)

section Kan

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host} {rank : FormationRank} {arity : Nat}
variable {family : Expr .formation count (scope.dimensionCount + 1)}
variable {ambient : Lexical.TypeReading (Russell.UATransport.intervalProduct context)}
variable {capCode : CutSource scope decls} {cap : SurfaceReading scope}
variable {guards : Fin arity → WrittenFace scope}
variable {walls : ∀ i, WallSource (decls := decls) guards i}
variable {sides : ∀ i, SurfaceReading (.dimension (.face scope (guards i).interpret.face))}

/-- The overlap test compares whole lines. On full rows this gives
equality of the complete converted sections, including all interval
coordinates, once the identical written faces are identified. -/
theorem fullWall_sections_heq
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (left right : Fin arity) (fullLeft : FullWall (guards left)) (fullRight : FullWall (guards right)) :
    HEq (boundary.walls left).member (boundary.walls right).member :=
  line_sections_heq (congrArg WrittenFace.interpret (fullWall_guards_eq fullLeft fullRight))
    (boundary.walls left).member (boundary.walls right).member
    (fun site onLeft onRight => boundary.fits.agrees left right site onLeft onRight)

/-- Two full-wall contractions choosing the same row may disagree
on both written annotations. Join the inner annotation in the actual
wall scope. Recheck the resulting cut at the upper endpoint and use
its accepted conversion to join the outer annotations. -/
theorem kanFull_sameWall_annotation_join (base : RootRelation)
    (injective : ∀ {n d : Nat} {left right : Expr .formation n d}, rank left = rank right → left = right)
    (familyAt : Forms host scope.dimension decls.dimensionExtension family ambient)
    (capAt : Derives host capCode cap) (wallsAt : ∀ i, Derives host (walls i) (sides i))
    (boundary : KanPremises host.lexical ambient cap ⟨arity, guards, sides⟩)
    (index : Fin arity) (full : FullWall (guards index))
    {wallBefore wallAfter : Expr .formation count (scope.dimensionCount + 1)}
    {upperBefore upperAfter : Expr .formation count scope.dimensionCount}
    {wallBeforeMetadata wallAfterMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩)}
    {upperBeforeMetadata upperAfterMetadata : Option (ExpectedType.StandardPathHead
      ⟨_, .pull ambient.expected.form (endpointSite context true)⟩)}
    (beforeWall : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallBefore
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallBeforeMetadata⟩)
    (afterWall : Forms host (.dimension (.face scope (guards index).interpret.face))
      (decls.faceExtension (guards index).interpret.face).dimensionExtension wallAfter
      ⟨⟨_, .pull ambient.expected.form (guards index).interpret.includeInterval⟩, wallAfterMetadata⟩)
    (beforeUpper : Forms host scope decls upperBefore
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperBeforeMetadata⟩)
    (afterUpper : Forms host scope decls upperAfter
      ⟨⟨_, .pull ambient.expected.form (endpointSite context true)⟩, upperAfterMetadata⟩)
    (offered : host.lexical.conversions.query
      (.pull (.pull ambient.expected.form (guards index).interpret.includeInterval)
        (upperWallCut decls (guards index) full).geometry.map)
      (.pull ambient.expected.form (endpointSite context true)) =
      some (upperWallFrame decls (guards index) full ambient.expected.type).identityIso) :
    ReductionJoin (ContextStep (withAscriptionAliases base host rank))
      (fullWallTarget (guards index) full (walls index) wallBefore upperBefore)
      (fullWallTarget (guards index) full (walls index) wallAfter upperAfter) := by
  obtain ⟨wallCode, ⟨_, wallAt⟩, wallLeft, wallRight⟩ := choose_annotation (rank := rank) base
    beforeWall afterWall (wallsAt index) (boundary.wallsChecked index) injective
  let cut := upperWallCut decls (guards index) full
  let child : CutSource scope decls := CutSource.cut cut (.ascribeBuilt wallCode (walls index))
  have accepted : Derives host (.ascribeBuilt upperBefore child) _ :=
    (kanFullFace familyAt capAt wallsAt boundary index full wallAt beforeUpper offered).targetAt
  obtain ⟨_, _, operand, selected⟩ := Derives.ascribed_operand beforeUpper accepted
  obtain ⟨common, upperLeft, upperRight⟩ := ascriptions_join_of_separated_key base host rank beforeUpper afterUpper
    operand selected injective
  refine ⟨common, ?_, ?_⟩
  · exact (wallLeft.lift (fun term => CutSource.ascribeBuilt upperBefore (.cut cut term))
      (fun move => .single (ContextStep.ascribeBuilt upperBefore (ContextStep.cut cut move)))).trans upperLeft
  · exact (wallRight.lift (fun term => CutSource.ascribeBuilt upperAfter (.cut cut term))
      (fun move => .single (ContextStep.ascribeBuilt upperAfter (ContextStep.cut cut move)))).trans upperRight

end Kan

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
