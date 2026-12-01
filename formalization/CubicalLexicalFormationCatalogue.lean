import CubicalLexicalFormationSubstitution

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical

open FormationCompiler (Comparison Derivation)
open PresheafNat (terminal)
open ScheduledRussellProducts (Small)

/-- Closed entries carry their chosen native fibrant structure and
their actual formation over the terminal presheaf. -/
abbrev ClosedTypeCatalogue := Nat → Option (ExpectedType terminal)

namespace ClosedTypeCatalogue

private def terminalMap (context : Presheaf.{0}) : Map context terminal :=
  ⟨fun _ => (), fun _ _ => rfl⟩

private theorem terminalMap_compose {old new : Presheaf.{0}} (change : Map new old) :
    change.thenMap (terminalMap old) = terminalMap new :=
  Map.equal_of_apply_eq fun _ => rfl

/-- Read a closed type in an actual context by the unique map to the
terminal presheaf, retaining its declared formation under that pull. -/
def instantiate (closed : ExpectedType terminal) (context : Presheaf.{0}) : ExpectedType context :=
  ⟨closed.type.reindex (terminalMap context), .pull closed.form (terminalMap context)⟩

theorem instantiate_along (closed : ExpectedType terminal) {old new : Presheaf.{0}} (change : Map new old) :
    (instantiate closed new).type = (instantiate closed old).type.reindex change := by
  change closed.type.reindex (terminalMap new) = (closed.type.reindex (terminalMap old)).reindex change
  rw [closed.type.reindex_compose, terminalMap_compose]

/-- The target occurrence carries the literal same closed family
reindexed along the unique terminal map. Hence the actual canonical
comparison also preserves its chosen Kan operations. -/
def comparison (closed : ExpectedType terminal) {old new : Presheaf.{0}} (change : Map new old) :
    Comparison (instantiate closed new).type (instantiate closed old).type change :=
  cast (congrArg (fun moved : Small new => Comparison moved (instantiate closed old).type change)
    (instantiate_along closed change).symm) (Comparison.canonical (instantiate closed old).type change)

def lookup (catalogue : ClosedTypeCatalogue) {context : Presheaf.{0}} {count : Nat}
    (_scope : Telescope context count) (label : Nat) : Option (ExpectedType context) :=
  (catalogue label).map (fun closed => instantiate closed context)

def install (catalogue : ClosedTypeCatalogue) (host : LexicalHost) : LexicalHost :=
  { host with typeName := catalogue.lookup }

/-- Stability holds over every actual parameter map. Neither the
syntax of its substitution nor any term or conversion lookup is needed. -/
theorem lookupAlong (catalogue : ClosedTypeCatalogue) {old new : Presheaf.{0}} {n m : Nat}
    {source : Telescope old n} {target : Telescope new m} (change : Map new old)
    {label : Nat} {first : ExpectedType old} (accepted : catalogue.lookup source label = some first) :
    ∃ next, catalogue.lookup target label = some next ∧ Nonempty (Comparison next.type first.type change) := by
  obtain ⟨closed, selected, rfl⟩ := Option.map_eq_some_iff.mp accepted
  exact ⟨instantiate closed new, congrArg (Option.map (fun entry => instantiate entry new)) selected, ⟨comparison closed change⟩⟩

theorem namesAlong (catalogue : ClosedTypeCatalogue) (sourceHost targetHost : LexicalHost) :
    TypeNamesAlong (catalogue.install sourceHost) (catalogue.install targetHost) := by
  intro old new n m source target written geometry label first accepted
  exact catalogue.lookupAlong (source := source) (target := target) geometry.map accepted

end ClosedTypeCatalogue

namespace FormationCatalogueExample

open PresheafNat (fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open BoundSides (Dimension)

private def nat : ExpectedType terminal := ⟨fibrantNat, .given fibrantNat⟩

private def fn : ExpectedType terminal :=
  ⟨_, .pi nat.form (.pull nat.form nat.type.family.projection)⟩

private def catalogue : ClosedTypeCatalogue
  | 0 => some nat
  | 1 => some fn
  | _ => none

private def reject : LexicalHost where
  conversions := ⟨fun _ _ => none⟩
  typeName _ _ := none
  termName _ _ := none
  pathHead _ := none
  pathBoundary _ := none
  glueBoundary _ := none
  kanBoundary _ _ := none

private def host := catalogue.install reject

private abbrev source := Telescope.dimension (Telescope.term (.empty terminal) fibrantNat)
private abbrev target := Telescope.dimension (Telescope.empty terminal)

private def negative : Dimension 1 := .literal 0 false

private def writtenChange : LexicalSubstitution 1 1 0 1 :=
  ⟨fun _ => .name 7, fun _ => negative⟩

private def ordinaryPrefix : Map (intervalProduct terminal) fibrantNat.family.total :=
  ⟨fun site => ⟨site.1, (7 : Nat)⟩, fun _ _ => rfl⟩

private def actual : Map (intervalProduct terminal) (intervalProduct fibrantNat.family.total) :=
  MixedSubstitution.pairDimension ordinaryPrefix (DependentPaths.scopedPosition target negative)

private def geometry : LexicalSubstitution.Geometry source target writtenChange :=
  .ofMap actual (fun i => by
    change Fin 1 at i
    have only : i = 0 := Subsingleton.elim _ _
    subst i
    exact Map.equal_of_apply_eq fun _ => rfl)

theorem mixed_example_coordinates :
    geometry.map.apply (d := 0) ((), intervalEndpoint false) = (⟨(), (7 : Nat)⟩, intervalEndpoint true) :=
  rfl

private def nested : LexicalType 1 1 := .pi (.name 1) (.sigma (.name 0) (.name 1))

private theorem namedNat {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) : Forms host scope decl (.name 0) ⟨ClosedTypeCatalogue.instantiate nat context, none⟩ :=
  .name rfl

private theorem namedFunction {context : Presheaf.{0}} {scope : Telescope context count}
    (decl : VariableDeclarations scope) : Forms host scope decl (.name 1) ⟨ClosedTypeCatalogue.instantiate fn context, none⟩ :=
  .name rfl

/-- An ordinary binder followed by a signed dimension is specialized
to a numeral and the reversed dimension. Nested ordinary formation
rechecks with its actual dependent maps under the closed catalogue. -/
theorem nested_ordinary_rechecks :
    ∃ (original : TypeReading _),
      inferTypeWithDeclarations host source (VariableDeclarations.default source) nested = some original ∧
      ∃ next : TypeReading _,
        inferTypeWithDeclarations host target (VariableDeclarations.default target) (nested.subst writtenChange) = some next ∧
        Nonempty (Comparison next.expected.type original.expected.type geometry.map) := by
  have sourceForms : ∃ reading, Forms host source (VariableDeclarations.default source) nested reading := by
    exact ⟨_, .pi (namedFunction _) (.sigma (namedNat _) (namedFunction _))⟩
  obtain ⟨original, formed⟩ := sourceForms
  obtain ⟨rechecked⟩ := recheckOrdinaryFormation (catalogue.namesAlong reject reject) geometry
    (VariableDeclarations.default source) (VariableDeclarations.default target) formed (by simp [nested, containsPath])
  exact ⟨original, (inferType_iff host _ _ _ _).mpr formed, rechecked.reading, rechecked.accepts, ⟨rechecked.comparison⟩⟩

#guard (inferType host source nested).isSome
#guard (inferType host target (nested.subst writtenChange)).isSome
#guard (inferType host target (.name 2)).isNone

end FormationCatalogueExample

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.Lexical
