import CubicalLexicalFormationSubstitution
import CubicalLexicalReadback

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open DependentKan (Exterior Sides Valid endpointComparison sideComparison)
open DependentPaths (Ambient endpointSite)
open FormationCompiler (Comparison Derivation)
open LexicalSubstitution (Geometry)
open MixedSubstitution (liftDimension)

@[simp] theorem wallCount_subst (sigma : LexicalSubstitution n d m e) :
    (walls : LexicalWalls n d) → wallCount (walls.subst sigma) = wallCount walls
  | .empty => rfl
  | .extend _ _ rest => congrArg (· + 1) (wallCount_subst sigma rest)

theorem wallGuards_subst (sigma : LexicalSubstitution n d m e) :
    (walls : LexicalWalls n d) →
    wallGuards (walls.subst sigma) = (wallGuards walls).map (fun guard => guard.subst sigma.dimension)
  | .empty => rfl
  | .extend guard _ rest => congrArg (List.cons (guard.subst sigma.dimension)) (wallGuards_subst sigma rest)

abbrev wallExteriors {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : Ambient context} {form : Derivation _ ambient} (walls : WallReadings scope form) :
    Fin walls.arity → Exterior context := fun index => (walls.guards index).interpret

abbrev wallSections {context : Presheaf.{0}} {scope : Telescope context count}
    {ambient : Ambient context} {form : Derivation _ ambient} (walls : WallReadings scope form) :
    Sides (wallExteriors walls) ambient := fun index => (walls.checked index).member

section CheckedWallOrder

variable {sourceHost targetHost : LexicalHost} {old new : Presheaf.{0}}
variable {source : Telescope old n} {target : Telescope new m}
variable {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (geometry : Geometry source target sigma)
variable {sourceDecls : VariableDeclarations source} {targetDecls : VariableDeclarations target}
variable {ambient : Ambient old} {localType : Ambient new}
variable {oldForm : Derivation _ ambient} {newForm : Derivation _ localType}
variable {code : LexicalWalls n source.dimensionCount}
variable {first : WallReadings source oldForm} {next : WallReadings target newForm}

/-- Rechecking the substituted wall table preserves its order and
pulls exactly the exterior of each original entry. -/
theorem checkedWallExteriors_substitute
    (sourceAt : checkWallsWithDeclarations sourceHost source sourceDecls oldForm code = some first)
    (targetAt : checkWallsWithDeclarations targetHost target targetDecls newForm (code.subst sigma) = some next) :
    List.ofFn (wallExteriors next) = (List.ofFn (wallExteriors first)).map (fun face => face.pull geometry.map) := by
  change List.ofFn (WrittenFace.interpret ∘ next.guards) = (List.ofFn (WrittenFace.interpret ∘ first.guards)).map _
  rw [← List.map_ofFn, ← List.map_ofFn, checked_wall_guards _ _ _ _ targetAt,
    checked_wall_guards _ _ _ _ sourceAt, wallGuards_subst]
  simp only [List.map_map]
  exact List.map_congr_left (fun guard _ => geometry.writtenFace guard)

end CheckedWallOrder

/-- Match wall indices by their original position, including rows that
become empty or whose exteriors coincide after substitution. -/
structure WallOrder {old new : Presheaf.{0}} {n m : Nat} (change : Map new old)
    (first : Fin n → Exterior old) (next : Fin m → Exterior new) where
  arity : n = m
  faces : (fun index => next (index.cast arity)) = fun index => (first index).pull change

private theorem ofFn_cast {n m : Nat} {A : Type u} (same : n = m) (entries : Fin m → A) :
    List.ofFn (fun index : Fin n => entries (index.cast same)) = List.ofFn entries := by
  subst m
  rfl

private theorem ofFn_injective {count : Nat} {A : Type u} {first next : Fin count → A}
    (same : List.ofFn first = List.ofFn next) : first = next := by
  funext index
  have row := congrArg (fun items : List A => items[index.val]?) same
  simpa only [List.getElem?_ofFn, dite_eq_left index.isLt, Option.some.injEq] using row

private theorem WallOrder.ofList {old new : Presheaf.{0}} {n m : Nat} {change : Map new old}
    {first : Fin n → Exterior old} {next : Fin m → Exterior new}
    (same : List.ofFn next = (List.ofFn first).map (fun face => face.pull change)) : WallOrder change first next :=
  have arity : n = m := by simpa only [List.length_ofFn, List.length_map] using (congrArg List.length same).symm
  ⟨arity, ofFn_injective ((ofFn_cast arity next).trans (same.trans List.map_ofFn))⟩

theorem checkedWallOrder {sourceHost targetHost : LexicalHost} {old new : Presheaf.{0}}
    {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount} (geometry : Geometry source target sigma)
    {sourceDecls : VariableDeclarations source} {targetDecls : VariableDeclarations target}
    {ambient : Ambient old} {localType : Ambient new} {oldForm : Derivation _ ambient} {newForm : Derivation _ localType}
    {code : LexicalWalls n source.dimensionCount} {first : WallReadings source oldForm} {next : WallReadings target newForm}
    (sourceAt : checkWallsWithDeclarations sourceHost source sourceDecls oldForm code = some first)
    (targetAt : checkWallsWithDeclarations targetHost target targetDecls newForm (code.subst sigma) = some next) :
    WallOrder geometry.map (wallExteriors first) (wallExteriors next) :=
  .ofList (checkedWallExteriors_substitute geometry sourceAt targetAt)

/-- Transport the types of whole checked wall sections along the proved
ordered face equalities. No wall section is recomputed. -/
def WallOrder.transportSides {old new : Presheaf.{0}} {n m : Nat} {change : Map new old}
    {first : Fin n → Exterior old} {next : Fin m → Exterior new} (order : WallOrder change first next)
    {localType : Ambient new} (sections : Sides next localType) : Sides (fun index => (first index).pull change) localType :=
  Eq.mp (congrArg (fun faces => Sides faces localType) order.faces) (fun index => sections (index.cast order.arity))

/-- The actual target box satisfies both boundary laws and compares
at its upper fibre. The comparisons concern entire operand sections. -/
theorem WallOrder.valid_compares {old new : Presheaf.{0}} {n m : Nat} {change : Map new old}
    {ambient : Ambient old} {localType : Ambient new}
    {first : Fin n → Exterior old} {next : Fin m → Exterior new} (order : WallOrder change first next)
    (comparison : Comparison localType ambient (liftDimension change))
    {oldCap : Section (ambient.reindex (endpointSite old false))} {oldWalls : Sides first ambient}
    {newCap : Section (localType.reindex (endpointSite new false))} {newWalls : Sides next localType}
    (valid : Valid first oldCap oldWalls)
    (matchesCap : Section.Compares (endpointComparison comparison false) oldCap newCap)
    (matchesWalls : ∀ i, Section.Compares (sideComparison comparison (first i)) (oldWalls i)
      (order.transportSides newWalls i)) :
    ∃ ready : Valid next newCap newWalls,
      Section.Compares (endpointComparison comparison true) (DependentKan.compose valid) (DependentKan.compose ready) := by
  rcases order with ⟨arity, same⟩
  subst m
  change next = (fun index => (first index).pull change) at same
  subst next
  exact ⟨DependentKan.valid_substitute comparison valid matchesCap matchesWalls,
    DependentKan.compose_substitute comparison valid matchesCap matchesWalls⟩

private theorem liftDimension_heq {old first next : Presheaf.{0}} (contexts : first = next)
    {before : Map first old} {after : Map next old} (same : HEq before after) :
    HEq (liftDimension before) (liftDimension after) := by
  subst next
  cases eq_of_heq same
  rfl

/-- The lexical wall-lift opens a fresh dimension in the actual
restricted context, and is the dimension lift of its face map. -/
theorem kanWallGeometry_map {old new : Presheaf.{0}}
    {source : Telescope old n} {target : Telescope new m}
    {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount} (geometry : Geometry source target sigma)
    (guard : BoundSides.Dimension source.dimensionCount) :
    HEq ((geometry.underWrittenFace guard).underDimension.map)
      (liftDimension ((WrittenFace.ofScoped source guard).interpret.face.contextMap geometry.map)) := by
  change HEq (liftDimension (geometry.underWrittenFace guard).map) _
  have same := congrArg DependentKan.Exterior.face (geometry.writtenFace guard)
  exact liftDimension_heq (congrArg Face.context same) (geometry.underFaceOf_map same)

section KanRule

variable {sourceHost targetHost : LexicalHost} {old new : Presheaf.{0}}
variable {source : Telescope old n} {target : Telescope new m}
variable {sigma : LexicalSubstitution n source.dimensionCount m target.dimensionCount}
variable (geometry : Geometry source target sigma)
variable {sourceDecls : VariableDeclarations source} {targetDecls : VariableDeclarations target}
variable {original : TypeReading (Russell.UATransport.intervalProduct old)}
variable {localForm : TypeReading (Russell.UATransport.intervalProduct new)}

/-- Accepted source and target premises determine lexical Kan rules in
their actual contexts. Pulling the exteriors keeps their order, and the
Cartesian comparison replays lower and overlap equations of entire walls. -/
theorem recheckKanComposition
    {family : LexicalType n (source.dimensionCount + 1)}
    {capCode : LexicalTerm n source.dimensionCount} {wallsCode : LexicalWalls n source.dimensionCount}
    {firstCap : SurfaceAt source (.pull original.expected.form (endpointSite old false))}
    {nextCap : SurfaceAt target (.pull localForm.expected.form (endpointSite new false))}
    {firstWalls : WallReadings source original.expected.form} {nextWalls : WallReadings target localForm.expected.form}
    (sourceFormed : Forms sourceHost (.dimension source) sourceDecls.dimensionExtension family original)
    (targetFormed : Forms targetHost (.dimension target) targetDecls.dimensionExtension
      (family.subst sigma.dimensionBinder) localForm)
    (comparison : Comparison localForm.expected.type original.expected.type geometry.underDimension.map)
    (sourceCapAt : Checks sourceHost source sourceDecls capCode
      ⟨⟨_, .pull original.expected.form (endpointSite old false)⟩, none⟩ firstCap)
    (targetCapAt : Checks targetHost target targetDecls (capCode.subst sigma)
      ⟨⟨_, .pull localForm.expected.form (endpointSite new false)⟩, none⟩ nextCap)
    (sourceWallsAt : checkWallsWithDeclarations sourceHost source sourceDecls original.expected.form wallsCode = some firstWalls)
    (targetWallsAt : checkWallsWithDeclarations targetHost target targetDecls localForm.expected.form (wallsCode.subst sigma) =
      some nextWalls)
    (matchesCap : Section.Compares (endpointComparison comparison false) firstCap.member nextCap.member)
    (matchesWalls : ∀ i, Section.Compares (sideComparison comparison (wallExteriors firstWalls i))
      (wallSections firstWalls i) ((checkedWallOrder geometry sourceWallsAt targetWallsAt).transportSides (wallSections nextWalls) i))
    (sourceValid : Valid (wallExteriors firstWalls) firstCap.member (wallSections firstWalls))
    {firstTest : DependentKan.BoundaryCheck (wallExteriors firstWalls) original.expected.type}
    (sourceOffers : sourceHost.kanBoundary (wallExteriors firstWalls) original.expected.type = some firstTest)
    {nextTest : DependentKan.BoundaryCheck (wallExteriors nextWalls) localForm.expected.type}
    (targetOffers : targetHost.kanBoundary (wallExteriors nextWalls) localForm.expected.type = some nextTest) :
    ∃ (ready : Valid (wallExteriors nextWalls) nextCap.member (wallSections nextWalls))
      (firstRead : SurfaceReading source) (nextRead : SurfaceReading target),
      synthesizeWithDeclarations sourceHost source sourceDecls (.compose family capCode wallsCode) = some firstRead ∧
      synthesizeWithDeclarations targetHost target targetDecls ((LexicalTerm.compose family capCode wallsCode).subst sigma) =
        some nextRead ∧
      firstRead.inferredMember = ⟨_, DependentKan.compose sourceValid, .pull original.expected.form (endpointSite old true)⟩ ∧
      nextRead.inferredMember = ⟨_, DependentKan.compose ready, .pull localForm.expected.form (endpointSite new true)⟩ ∧
      Section.Compares (endpointComparison comparison true) (DependentKan.compose sourceValid) (DependentKan.compose ready) ∧
      nextRead.term.ruleTree = .node .kan (nextCap.term.ruleTree :: List.ofFn (fun i => (nextWalls.checked i).term.ruleTree)) := by
  obtain ⟨ready, compared⟩ := (checkedWallOrder geometry sourceWallsAt targetWallsAt).valid_compares
    comparison sourceValid matchesCap matchesWalls
  let firstRead := SurfaceReading.ofDecorated (.compose (wallExteriors firstWalls) firstWalls.guards rfl
    original.expected.form firstCap.term (fun i => (firstWalls.checked i).term) sourceValid)
  let nextRead := SurfaceReading.ofDecorated (.compose (wallExteriors nextWalls) nextWalls.guards rfl
    localForm.expected.form nextCap.term (fun i => (nextWalls.checked i).term) ready)
  have sourceChecked : Synthesizes sourceHost source sourceDecls (.compose family capCode wallsCode) firstRead :=
    .compose sourceFormed sourceCapAt ((checkWalls_iff sourceHost _ _ _ _ _).mp sourceWallsAt) sourceOffers sourceValid
  have targetChecked : Synthesizes targetHost target targetDecls ((LexicalTerm.compose family capCode wallsCode).subst sigma) nextRead :=
    .compose targetFormed targetCapAt ((checkWalls_iff targetHost _ _ _ _ _).mp targetWallsAt) targetOffers ready
  exact ⟨ready, firstRead, nextRead, (synthesize_iff sourceHost _ _ _ _).mpr sourceChecked,
    (synthesize_iff targetHost _ _ _ _).mpr targetChecked, rfl, rfl, compared, rfl⟩

end KanRule

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
