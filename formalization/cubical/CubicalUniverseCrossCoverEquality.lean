import CubicalUniverseSourceEquality

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition

open BoundSides (CubeSub)
open DependentPaths (genericSite)
open MixedSubstitution (Code liftDimension)
open Russell (universeKan)
open Russell.UATransport (intervalProduct)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {registry : Conversions}

namespace CrossCover

/-- First enter the left face, restrict by the right face, then add the generic dimension. -/
abbrev overlapScope (scope : Telescope context count) (left right : Face context) :=
  Telescope.dimension (.face (.face scope left) (right.pull (forgetFace left)))

def restrictLeft (scope : Telescope context count) (left right : Face context)
    (wall : CodeTerm (.dimension (.face scope left))) : CodeTerm (overlapScope scope left right) :=
  .substitute (overlapScope scope left right)
    (Code.factor (.dimension (.face scope left)) (liftDimension (forgetFace (right.pull (forgetFace left))))) wall

def restrictRight (scope : Telescope context count) (left right : Face context)
    (wall : CodeTerm (.dimension (.face scope right))) : CodeTerm (overlapScope scope left right) :=
  .substitute (overlapScope scope left right)
    (Code.factor (.dimension (.face scope right)) (liftDimension (right.contextMap (forgetFace left)))) wall

private theorem genericLine_along {X Y : Presheaf.{0}} (change : Map X Y)
    (wall : Map (intervalProduct Y) Codes) (site : X.At d) :
    (genericLine ((liftDimension change).thenMap wall)).apply site = (genericLine wall).apply (change.apply site) :=
  congrArg wall.apply (Prod.ext (change.natural site CubeSub.weaken).symm rfl)

private theorem overlap_line_eq (left right : Face context)
    {leftWall : CodeTerm (.dimension (.face scope left))} {rightWall : CodeTerm (.dimension (.face scope right))}
    (compared : CodeEquation registry (restrictLeft scope left right leftWall) (restrictRight scope left right rightWall))
    {leftCode : Map (intervalProduct left.context) Codes} {rightCode : Map (intervalProduct right.context) Codes}
    (leftRead : Elaborates registry leftWall leftCode) (rightRead : Elaborates registry rightWall rightCode)
    (site : context.At d) (onLeft : left.holds site) (onRight : right.holds site) :
    (genericLine leftCode).apply ⟨site, onLeft⟩ = (genericLine rightCode).apply ⟨site, onRight⟩ := by
  let overlapSite : (right.pull (forgetFace left)).context.At d := ⟨⟨site, onLeft⟩, onRight⟩
  have same := compared.interpretation_eq (.substitute _ _ leftRead) (.substitute _ _ rightRead)
  have atGeneric := congrArg (fun wall => (genericLine wall).apply overlapSite) same
  exact (genericLine_along (forgetFace (right.pull (forgetFace left))) leftCode overlapSite).symm.trans
    (atGeneric.trans (genericLine_along (right.contextMap (forgetFace left)) rightCode overlapSite))

end CrossCover

/-- The face tables can have different arities. Their unions are compared as faces,
and each side equation is a source derivation in the common overlap telescope. -/
structure CrossCoverAgreement (registry : Conversions) (leftRules : Rules scope leftArity)
    (rightRules : Rules scope rightArity) (leftCap rightCap : CodeTerm scope)
    (leftWalls : (i : Fin leftArity) → CodeTerm (leftRules.sideScope i))
    (rightWalls : (j : Fin rightArity) → CodeTerm (rightRules.sideScope j)) : Prop where
  cap : CodeEquation registry leftCap rightCap
  extent : ∀ {d} (site : context.At d),
    (DependentKan.cover leftRules.faces).holds site ↔ (DependentKan.cover rightRules.faces).holds site
  overlap : ∀ i j, CodeEquation registry
    (CrossCover.restrictLeft scope (leftRules.faces i).face (rightRules.faces j).face (leftWalls i))
    (CrossCover.restrictRight scope (leftRules.faces i).face (rightRules.faces j).face (rightWalls j))

namespace CrossCoverAgreement

variable {leftRules : Rules scope leftArity} {rightRules : Rules scope rightArity}
variable {leftCap rightCap : CodeTerm scope}
variable {leftWalls : (i : Fin leftArity) → CodeTerm (leftRules.sideScope i)}
variable {rightWalls : (j : Fin rightArity) → CodeTerm (rightRules.sideScope j)}

theorem box_eq (agreement : CrossCoverAgreement registry leftRules rightRules leftCap rightCap leftWalls rightWalls)
    {leftLower rightLower : Map context Codes} {leftSides : Walls leftRules.faces} {rightSides : Walls rightRules.faces}
    (leftCapRead : Elaborates registry leftCap leftLower) (rightCapRead : Elaborates registry rightCap rightLower)
    (leftWallReads : ∀ i, Elaborates registry (leftWalls i) (leftSides i))
    (rightWallReads : ∀ j, Elaborates registry (rightWalls j) (rightSides j))
    (leftBoundary : Boundary leftLower leftSides) (rightBoundary : Boundary rightLower rightSides)
    (site : context.At d) : box leftBoundary site = box rightBoundary site := by
  refine Box.ext_components rfl (Extent.ext_holds fun sub => agreement.extent (context.restrict site sub)) ?_ ?_
  · exact congrArg (fun lower => lower.apply site) (agreement.cap.interpretation_eq leftCapRead rightCapRead)
  · intro e sub leftActive rightActive
    obtain ⟨i, onLeft⟩ := leftActive
    obtain ⟨j, onRight⟩ := rightActive
    have whole := CrossCover.overlap_line_eq (leftRules.faces i).face (rightRules.faces j).face
      (agreement.overlap i j) (leftWallReads i) (rightWallReads j) (context.restrict site sub) onLeft onRight
    exact (box_row leftBoundary site sub _ i onLeft).trans (whole.trans (box_row rightBoundary site sub _ j onRight).symm)

/-- Separately accepted compositions give the same compiled code map. -/
theorem code_eq (agreement : CrossCoverAgreement registry leftRules rightRules leftCap rightCap leftWalls rightWalls)
    {leftCode rightCode : Map context Codes}
    (leftRead : Elaborates registry (.compose leftRules leftCap leftWalls) leftCode)
    (rightRead : Elaborates registry (.compose rightRules rightCap rightWalls) rightCode) : leftCode = rightCode := by
  cases leftRead with
  | compose _ leftCapRead leftWallReads leftReady =>
    cases rightRead with
    | compose _ rightCapRead rightWallReads rightReady =>
      apply Map.equal_of_apply_eq
      intro d site
      rw [compose_exact, compose_exact]
      exact universeKan.compose_equal
        (agreement.box_eq leftCapRead rightCapRead leftWallReads rightWallReads _ _ site) _ _

/-- Same code means the same decoded family and the same chosen Kan operation. -/
theorem decoded_eq (agreement : CrossCoverAgreement registry leftRules rightRules leftCap rightCap leftWalls rightWalls)
    {leftCode rightCode : Map context Codes}
    (leftRead : Elaborates registry (.compose leftRules leftCap leftWalls) leftCode)
    (rightRead : Elaborates registry (.compose rightRules rightCap rightWalls) rightCode) :
    Russell.decodeFibrant leftCode = Russell.decodeFibrant rightCode :=
  congrArg Russell.decodeFibrant (agreement.code_eq leftRead rightRead)

/-- After pushing an actual mixed substitution into both independently rechecked composites,
the inferred maps still agree. Each table supplies its own checked pullback faces. -/
theorem infer_reindex_eq
    (agreement : CrossCoverAgreement registry leftRules rightRules leftCap rightCap leftWalls rightWalls)
    {leftCode rightCode : Map context Codes}
    (leftRead : Elaborates registry (.compose leftRules leftCap leftWalls) leftCode)
    (rightRead : Elaborates registry (.compose rightRules rightCap rightWalls) rightCode)
    {target : Presheaf.{0}} (targetScope : Telescope target targetCount) {change : Map target context}
    (written : Code target scope change)
    (leftCheck : BoundaryCheck (fun i => (leftRules.faces i).pull change))
    (rightCheck : BoundaryCheck (fun j => (rightRules.faces j).pull change)) :
    (CodeTerm.reindexComposition targetScope leftRules written leftCheck leftCap leftWalls).infer registry =
      (CodeTerm.reindexComposition targetScope rightRules written rightCheck rightCap rightWalls).infer registry := by
  rw [CodeTerm.reindexComposition_exact _ _ _ ((CodeTerm.infer_iff _ _ _).mpr leftRead),
    CodeTerm.reindexComposition_exact _ _ _ ((CodeTerm.infer_iff _ _ _).mpr rightRead),
    agreement.code_eq leftRead rightRead]

end CrossCoverAgreement

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition
