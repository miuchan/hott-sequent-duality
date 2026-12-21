import CubicalRawUniverseKanElaboration
import CubicalRawGlueReduction

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition

open BoundSides (CubeSub)
open DependentKan (Exterior)
open DependentPaths (endpointSite genericSite generic_endpoint)
open MixedSubstitution (Code)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {registry : Conversions}

/-- Restriction to a whole written face is literally the upper code of that wall. -/
theorem compose_on_face {faces : Fin arity → Exterior context} {cap : Map context Codes} {walls : Walls faces}
    (boundary : Boundary cap walls) (index : Fin arity) :
    (forgetFace (faces index).face).thenMap (compose boundary) =
      (endpointSite (faces index).face.context true).thenMap (walls index) := by
  apply Map.equal_of_apply_eq
  intro d site
  have active : (faces index).face.holds (context.restrict site.val CubeSub.identity) :=
    (context.identity site.val).symm ▸ site.property
  have sameSite : (⟨context.restrict site.val CubeSub.identity, active⟩ : (faces index).face.context.At d) = site :=
    Subtype.ext (context.identity site.val)
  have found := compose_on_row boundary site.val CubeSub.identity index active
  rw [Codes.identity, sameSite] at found
  exact found.trans (((walls index).natural (genericSite (faces index).face.context site) (CubeSub.close true)).trans
    (congrArg (walls index).apply (generic_endpoint (faces index).face.context site true)))

/-- The checked source full-face equation compares rechecking the restricted composite
with rechecking the upper endpoint of the actual whole wall in its own scope. -/
theorem infer_full_face (rules : Rules scope arity) {cap : CodeTerm scope}
    {walls : (index : Fin arity) → CodeTerm (rules.sideScope index)} {selected : Map context Codes}
    (accepted : Elaborates registry (.compose rules cap walls) selected) (index : Fin arity) :
    let faceScope := Telescope.face scope (rules.faces index).face
    (CodeTerm.substitute faceScope (Code.factor scope (forgetFace (rules.faces index).face))
      (.compose rules cap walls)).infer registry =
    (CodeTerm.substitute faceScope
      (Code.factor (rules.sideScope index) (endpointSite (rules.faces index).face.context true))
      (walls index)).infer registry := by
  dsimp only
  have read := (CodeTerm.infer_iff _ _ _).mpr accepted
  cases accepted with
  | compose _ _ wallReads ready =>
    rw [CodeTerm.infer_substitute, CodeTerm.infer_substitute, read,
      (CodeTerm.infer_iff _ _ _).mpr (wallReads index), Option.map_some, Option.map_some]
    exact congrArg some (compose_on_face ((rules.checking.exact _ _).mp ready) index)

/-- Source equations for recursively composed Russell codes. The cap is compared in the
base scope. Each wall is compared in its own face scope with a fresh dimension. -/
inductive CodeEquation (registry : Conversions) : {context : Presheaf.{0}} → {count : Nat} →
    {scope : Telescope context count} →
    CodeTerm scope → CodeTerm scope → Prop
  | written {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {first next : WrittenRussell scope} (step : WrittenRussell.CodeStep first next) :
      CodeEquation registry (.written first) (.written next)
  | refl {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} (term : CodeTerm scope) :
      CodeEquation registry term term
  | symm {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {first next : CodeTerm scope} :
      CodeEquation registry first next → CodeEquation registry next first
  | trans {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} {first middle next : CodeTerm scope} :
      CodeEquation registry first middle → CodeEquation registry middle next → CodeEquation registry first next
  | substitute {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {first next : CodeTerm scope} {target : Presheaf.{0}} {change : Map target context}
      (targetScope : Telescope target targetCount) (written : Code target scope change) :
      CodeEquation registry first next →
      CodeEquation registry (.substitute targetScope written first) (.substitute targetScope written next)
  | identity {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count} (term : CodeTerm scope) :
      CodeEquation registry (.substitute scope (Code.factor scope (Map.identityMap context)) term) term
  | fuse {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      {middle target : Presheaf.{0}} {firstChange : Map middle context} {nextChange : Map target middle}
      {middleScope : Telescope middle middleCount} (targetScope : Telescope target targetCount)
      (earlier : Code middle scope firstChange) (later : Code target middleScope nextChange) (term : CodeTerm scope) :
      CodeEquation registry (.substitute targetScope later (.substitute middleScope earlier term))
        (.substitute targetScope (earlier.precompose nextChange) term)
  | compose {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      (rules : Rules scope arity) {firstCap nextCap : CodeTerm scope}
      {firstWalls nextWalls : (i : Fin arity) → CodeTerm (rules.sideScope i)} :
      CodeEquation registry firstCap nextCap → (∀ i, CodeEquation registry (firstWalls i) (nextWalls i)) →
      CodeEquation registry (.compose rules firstCap firstWalls) (.compose rules nextCap nextWalls)
  | fullFace {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
      (rules : Rules scope arity) {cap : CodeTerm scope}
      {walls : (index : Fin arity) → CodeTerm (rules.sideScope index)} {selected : Map context Codes}
      (accepted : Elaborates registry (.compose rules cap walls) selected) (index : Fin arity) :
      CodeEquation registry
        (.substitute (.face scope (rules.faces index).face)
          (Code.factor scope (forgetFace (rules.faces index).face)) (.compose rules cap walls))
        (.substitute (.face scope (rules.faces index).face)
          (Code.factor (rules.sideScope index) (endpointSite (rules.faces index).face.context true))
          (walls index))

private theorem rebuild_composition (rules : Rules scope arity) {firstCap nextCap : CodeTerm scope}
    {firstWalls nextWalls : (i : Fin arity) → CodeTerm (rules.sideScope i)}
    (capSame : firstCap.infer registry = nextCap.infer registry)
    (wallsSame : ∀ i, (firstWalls i).infer registry = (nextWalls i).infer registry)
    {selected : Map context Codes} (accepted : Elaborates registry (.compose rules firstCap firstWalls) selected) :
    Elaborates registry (.compose rules nextCap nextWalls) selected := by
  cases accepted with
  | compose _ capRead wallReads ready =>
    exact .compose rules
      ((CodeTerm.infer_iff _ _ _).mp (capSame.symm.trans ((CodeTerm.infer_iff _ _ _).mpr capRead)))
      (fun i => (CodeTerm.infer_iff _ _ _).mp ((wallsSame i).symm.trans ((CodeTerm.infer_iff _ _ _).mpr (wallReads i))))
      ready

private theorem infer_composition_congr (rules : Rules scope arity) {firstCap nextCap : CodeTerm scope}
    {firstWalls nextWalls : (i : Fin arity) → CodeTerm (rules.sideScope i)}
    (capSame : firstCap.infer registry = nextCap.infer registry)
    (wallsSame : ∀ i, (firstWalls i).infer registry = (nextWalls i).infer registry) :
    (CodeTerm.compose rules firstCap firstWalls).infer registry =
      (CodeTerm.compose rules nextCap nextWalls).infer registry := by
  apply Option.ext
  intro result
  change (_ = some result) ↔ (_ = some result)
  simp only [CodeTerm.infer_iff]
  exact ⟨rebuild_composition rules capSame wallsSame, rebuild_composition rules capSame.symm fun i => (wallsSame i).symm⟩

private theorem infer_written (term : WrittenRussell scope) :
    (CodeTerm.written term).infer registry = term.infer registry := by
  simp only [CodeTerm.infer, CodeTerm.certify]
  split <;> rename_i read <;> exact read.symm

namespace CodeEquation

/-- Both source derivations check to the same whole code map. In the composition case
the same boundary test is run on the same actual line maps, including their generic dimensions. -/
theorem infer_eq {first next : CodeTerm scope} (equation : CodeEquation registry first next) :
    first.infer registry = next.infer registry := by
  induction equation with
  | written step => simpa only [infer_written] using step.infer_same registry
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ firstIH nextIH => exact firstIH.trans nextIH
  | substitute _ _ _ ih => rw [CodeTerm.infer_substitute, CodeTerm.infer_substitute, ih]
  | identity term =>
    rw [CodeTerm.infer_substitute]
    cases term.infer registry <;> rfl
  | fuse _ _ _ term =>
    simp only [CodeTerm.infer_substitute, Option.map_map, Function.comp_def]
    rfl
  | compose rules _ _ capIH wallIH => exact infer_composition_congr rules capIH wallIH
  | fullFace rules accepted index => exact infer_full_face rules accepted index

theorem elaborates_iff {first next : CodeTerm scope} (equation : CodeEquation registry first next)
    (selected : Map context Codes) : Elaborates registry first selected ↔ Elaborates registry next selected := by
  rw [← CodeTerm.infer_iff, ← CodeTerm.infer_iff, equation.infer_eq]

theorem interpretation_eq {first next : CodeTerm scope} (equation : CodeEquation registry first next)
    {before after : Map context Codes} (firstRead : Elaborates registry first before)
    (nextRead : Elaborates registry next after) : before = after := by
  have left := (CodeTerm.infer_iff _ _ _).mpr ((equation.elaborates_iff before).mp firstRead)
  exact Option.some.inj (left.symm.trans ((CodeTerm.infer_iff _ _ _).mpr nextRead))

/-- The equality in a face and dimension scope preserves the interpreted wall at the
generic dimension and after every further restriction of that whole cube. -/
theorem wall_restrict_eq {face : Exterior context}
    {first next : CodeTerm (.dimension (.face scope face.face))} (equation : CodeEquation registry first next)
    {before after : Map (Russell.UATransport.intervalProduct face.face.context) Codes}
    (firstRead : Elaborates registry first before) (nextRead : Elaborates registry next after)
    (site : face.face.context.At d) (sub : CubeSub (d+1) e) :
    Codes.restrict ((genericLine before).apply site) sub = Codes.restrict ((genericLine after).apply site) sub := by
  rw [equation.interpretation_eq firstRead nextRead]

/-- An actual checked cap equation and a checked equation for every whole wall
identify both interpreted boxes at each generalized site. -/
theorem composition_box_eq (rules : Rules scope arity) {firstCap nextCap : CodeTerm scope}
    {firstWalls nextWalls : (i : Fin arity) → CodeTerm (rules.sideScope i)}
    (capSame : CodeEquation registry firstCap nextCap)
    (wallSame : ∀ i, CodeEquation registry (firstWalls i) (nextWalls i))
    {leftCap rightCap : Map context Codes} {leftWalls rightWalls : Walls rules.faces}
    (leftCapRead : Elaborates registry firstCap leftCap) (rightCapRead : Elaborates registry nextCap rightCap)
    (leftWallReads : ∀ i, Elaborates registry (firstWalls i) (leftWalls i))
    (rightWallReads : ∀ i, Elaborates registry (nextWalls i) (rightWalls i))
    (leftBoundary : Boundary leftCap leftWalls) (rightBoundary : Boundary rightCap rightWalls) (site : context.At d) :
    box leftBoundary site = box rightBoundary site := by
  have caps := capSame.interpretation_eq leftCapRead rightCapRead
  have walls : leftWalls = rightWalls := funext fun i => (wallSame i).interpretation_eq (leftWallReads i) (rightWallReads i)
  subst rightCap
  subst rightWalls
  rfl

/-- Push an actual mixed substitution into the cap and each whole face-restricted wall.
Each wall equation is substituted along the lifted face map, retaining its fresh dimension. -/
theorem reindex_composition (rules : Rules scope arity) {target : Presheaf.{0}} {change : Map target context}
    (targetScope : Telescope target targetCount) (written : Code target scope change)
    (check : BoundaryCheck (fun i => (rules.faces i).pull change)) {firstCap nextCap : CodeTerm scope}
    {firstWalls nextWalls : (i : Fin arity) → CodeTerm (rules.sideScope i)}
    (capSame : CodeEquation registry firstCap nextCap)
    (wallSame : ∀ i, CodeEquation registry (firstWalls i) (nextWalls i)) :
    CodeEquation registry (CodeTerm.reindexComposition targetScope rules written check firstCap firstWalls)
      (CodeTerm.reindexComposition targetScope rules written check nextCap nextWalls) :=
  .compose _ (.substitute _ _ capSame) fun i => .substitute _ _ (wallSame i)

/-- The source equation also identifies the decoded fibrant family, including its chosen
Kan operation. Mixed source substitutions are instances of `CodeEquation.substitute`. -/
theorem decoded_eq {first next : CodeTerm scope} (equation : CodeEquation registry first next)
    {before after : Map context Codes} (firstRead : Elaborates registry first before)
    (nextRead : Elaborates registry next after) : Russell.decodeFibrant before = Russell.decodeFibrant after :=
  congrArg Russell.decodeFibrant (equation.interpretation_eq firstRead nextRead)

end CodeEquation

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.UniverseComposition
