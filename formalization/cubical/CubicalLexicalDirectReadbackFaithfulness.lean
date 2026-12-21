import CubicalLexicalDirectCheckedReadingAliases
import CubicalLexicalLabelGraph

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open SimpleFunctions (ReductionPath)
open AnchoredNames

variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}
variable {host : Host}

private def bareLabel : CutSource scope decls → Option Nat
  | .name label => some label
  | _ => none

private theorem ScriptEquivalent.bareLabel_eq {first next : CutSource scope decls}
    (scripts : ScriptEquivalent first next) : bareLabel first = bareLabel next := by
  induction scripts with
  | symm _ ih => exact ih.symm
  | trans _ _ first next => exact first.trans next
  | _ => rfl

/-- No query between two derivations of the same type selects identity.
This still allows computations with genuine registered conversions. -/
def RejectsIdentityConversions (host : Host) : Prop :=
  ∀ {context : Presheaf.{0}} {type : Small context} (source target : Derivation context type),
    host.lexical.conversions.query source target ≠ some (FibrantIso.identity type)

private theorem endpointRepair_hasNoBareLabel {first next : CutSource scope decls}
    (step : EndpointRepairRoot host first next) : bareLabel first = none ∧ bareLabel next = none := by
  cases step with
  | toEndpoint fork _ =>
    obtain ⟨_, _, endpoint⟩ := fork.endpointShape
    exact ⟨congrArg bareLabel fork.betaShape, congrArg bareLabel endpoint⟩
  | toBeta fork _ =>
    obtain ⟨_, _, endpoint⟩ := fork.endpointShape
    exact ⟨congrArg bareLabel endpoint, congrArg bareLabel fork.betaShape⟩

private theorem scriptRoots_haveNoBareLabel (identity : RejectsIdentityConversions host)
    (live : Nonempty (context.At 0)) {first next : CutSource scope decls}
    (step : (scriptComputationsWithEmpty host).moves first next) :
    bareLabel first = none ∧ bareLabel next = none := by
  rcases step with (((((((principal | fusion) | repair) | erase) | bridge) | alias) | annotation) | empty)
  · cases principal with
    | unglueIdentity _ _ _ found => exact (identity _ _ found).elim
    | _ => exact ⟨rfl, rfl⟩
  · cases fusion <;> exact ⟨rfl, rfl⟩
  · obtain ⟨_, move, scripts⟩ := repair
    obtain ⟨source, target⟩ := endpointRepair_hasNoBareLabel move
    exact ⟨scripts.bareLabel_eq.symm.trans source, target⟩
  · cases erase with
    | erase _ _ found => exact (identity _ _ found).elim
  · cases bridge with
    | bridge erased _ =>
      cases erased with
      | erase _ _ found => exact (identity _ _ found).elim
  · cases alias <;> exact ⟨rfl, rfl⟩
  · cases annotation <;> exact ⟨rfl, rfl⟩
  · cases empty with
    | equation empty _ _ _ => exact (live.elim fun vertex => empty vertex).elim

private theorem scriptStep_hasNoBareLabel (identity : RejectsIdentityConversions host)
    (live : Nonempty (context.At 0)) {first next : CutSource scope decls}
    (step : ContextStep (scriptComputationsWithEmpty host) first next) :
    bareLabel first = none ∧ bareLabel next = none := by
  cases step with
  | root move => exact scriptRoots_haveNoBareLabel identity live move
  | _ => exact ⟨rfl, rfl⟩

private def classBareLabel : ScriptClass scope decls → Option Nat :=
  Quotient.lift bareLabel fun _ _ same => same.bareLabel_eq

private theorem classBareLabel_eq (identity : RejectsIdentityConversions host) (live : Nonempty (context.At 0))
    {first next : ScriptClass scope decls} (step : QuotientScriptStep (scriptComputationsWithEmpty host) first next) :
    classBareLabel first = classBareLabel next := by
  obtain ⟨_, _, move, rfl, rfl⟩ := step
  obtain ⟨a, b⟩ := scriptStep_hasNoBareLabel identity live move
  exact a.trans b.symm

/-- No finite zigzag of these actual compatible rules identifies two
different bare names in an inhabited context without identity offers. -/
theorem scriptNameConversion_iff (identity : RejectsIdentityConversions host) (live : Nonempty (context.At 0))
    (first next : Nat) :
    ScriptClassConversion (scriptComputationsWithEmpty host)
      (scriptClass (.name first : CutSource scope decls)) (scriptClass (.name next)) ↔ first = next := by
  constructor
  · intro path
    have invariant {a b : ScriptClass scope decls}
        (conversion : ScriptClassConversion (scriptComputationsWithEmpty host) a b) :
        classBareLabel a = classBareLabel b := by
      induction conversion with
      | refl => rfl
      | more signed _ ih =>
        exact (signed.elim (classBareLabel_eq identity live) (fun step => (classBareLabel_eq identity live step).symm)).trans ih
    exact Option.some.inj (invariant path)
  · rintro rfl
    exact .refl _

/-- An explicit table is indexed by the scope and its declarations.
An entry authorizes a proposed identification, which the ordinary
name-alias check still has to certify. -/
structure RegisteredAliases where
  allows : ∀ {site : Presheaf.{0}} {width : Nat} (scope : Telescope site width),
    VariableDeclarations scope → Nat → Nat → Prop

def RegisteredAliases.edge (table : RegisteredAliases) (host : Host) (decls : VariableDeclarations scope)
    (first next : Nat) : Prop :=
  table.allows scope decls first next ∧
    CheckedNameAliasRoot host (.name first : CutSource scope decls) (.name next)

def RegisteredAliases.rules (table : RegisteredAliases) (host : Host) : RootRelation :=
  ⟨fun {_ _ _ decls} first next => ∃ a b, table.edge host decls a b ∧ first = .name a ∧ next = .name b⟩

theorem RegisteredAliases.sound (table : RegisteredAliases) (host : Host) : RootSound (table.rules host) host := by
  rintro _ _ _ _ _ _ ⟨a, b, edge, rfl, rfl⟩
  exact checkedNameAliasRules_sound host edge.2

def RegisteredAliases.withScriptComputations (table : RegisteredAliases) (host : Host) : RootRelation :=
  ⟨fun first next => (scriptComputationsWithEmpty host).moves first next ∨ (table.rules host).moves first next⟩

private theorem RegisteredAliases.classStep_of_edge (table : RegisteredAliases)
    {first next : Nat} (edge : table.edge host decls first next) :
    QuotientScriptStep (table.withScriptComputations host)
      (scriptClass (.name first : CutSource scope decls)) (scriptClass (.name next)) :=
  ⟨_, _, .root (.inr ⟨_, _, edge, rfl, rfl⟩), rfl, rfl⟩

private theorem RegisteredAliases.classStep_cases (table : RegisteredAliases)
    (identity : RejectsIdentityConversions host) (live : Nonempty (context.At 0))
    {first next : ScriptClass scope decls}
    (step : QuotientScriptStep (table.withScriptComputations host) first next) :
    (classBareLabel first = none ∧ classBareLabel next = none) ∨
      ∃ a b, table.edge host decls a b ∧ first = scriptClass (.name a) ∧ next = scriptClass (.name b) := by
  obtain ⟨_, _, move, rfl, rfl⟩ := step
  have components : ContextStep (scriptComputationsWithEmpty host) _ _ ∨ ContextStep (table.rules host) _ _ :=
    move.splitRootUnion
  rcases components with old | alias
  · exact .inl (scriptStep_hasNoBareLabel identity live old)
  · cases alias with
    | root entry =>
      obtain ⟨a, b, license, rfl, rfl⟩ := entry
      exact .inr ⟨a, b, license, rfl, rfl⟩
    | _ => exact .inl ⟨rfl, rfl⟩

/-- In the extended compatible calculus, every conversion beginning
at a bare name stays among bare names and follows precisely the
certified table. In particular, a collision of native outputs does
not silently insert an edge into that table. -/
theorem RegisteredAliases.nameConversion_reaches (table : RegisteredAliases)
    (identity : RejectsIdentityConversions host) (live : Nonempty (context.At 0))
    {origin : Nat} {target : ScriptClass scope decls}
    (converted : ScriptClassConversion (table.withScriptComputations host)
      (scriptClass (.name origin : CutSource scope decls)) target) :
    ∃ to, target = scriptClass (.name to) ∧ ReductionPath
      (fun a b => table.edge host decls a b ∨ table.edge host decls b a) origin to := by
  have forward {start finish : ScriptClass scope decls}
      (path : ScriptClassConversion (table.withScriptComputations host) start finish)
      (origin : Nat) (begins : start = scriptClass (.name origin : CutSource scope decls)) :
      ∃ to, finish = scriptClass (.name to) ∧ ReductionPath
        (fun a b => table.edge host decls a b ∨ table.edge host decls b a) origin to := by
    induction path generalizing origin with
    | refl => exact ⟨origin, begins, .refl _⟩
    | @more start middle finish signed _ ih =>
      have classify : (classBareLabel start = none ∧ classBareLabel middle = none) ∨
          ∃ a b, (table.edge host decls a b ∨ table.edge host decls b a) ∧
            start = scriptClass (.name a) ∧ middle = scriptClass (.name b) := by
        rcases signed with directed | reversed
        · exact (table.classStep_cases identity live directed).imp_right
            (fun ⟨a, b, edge, exactA, exactB⟩ => ⟨a, b, .inl edge, exactA, exactB⟩)
        · exact (table.classStep_cases identity live reversed).elim
            (fun none => .inl ⟨none.2, none.1⟩)
            (fun ⟨a, b, edge, exactA, exactB⟩ => .inr ⟨b, a, .inr edge, exactB, exactA⟩)
      rcases classify with noName | ⟨a, b, edge, exactA, exactB⟩
      · rw [begins] at noName
        cases noName.1
      · have same : origin = a := Option.some.inj (congrArg classBareLabel (begins.symm.trans exactA))
        subst a
        obtain ⟨to, finishAt, tail⟩ := ih b exactB
        exact ⟨to, finishAt, .more edge tail⟩
  exact forward converted origin rfl

theorem RegisteredAliases.nameConversion_iff (table : RegisteredAliases)
    (identity : RejectsIdentityConversions host) (live : Nonempty (context.At 0)) (first next : Nat) :
    ScriptClassConversion (table.withScriptComputations host)
      (scriptClass (.name first : CutSource scope decls)) (scriptClass (.name next)) ↔
    ReductionPath (fun a b => table.edge host decls a b ∨ table.edge host decls b a) first next := by
  constructor
  · intro path
    obtain ⟨to, identifies, witnessed⟩ := table.nameConversion_reaches identity live path
    have same : next = to := Option.some.inj (congrArg classBareLabel identifies)
    exact same.symm ▸ witnessed
  · intro path
    exact path.lift (fun label => scriptClass (.name label : CutSource scope decls))
      (fun edge => .single (edge.elim (fun move => .inl (table.classStep_of_edge move))
        (fun move => .inr (table.classStep_of_edge move))))

/-- A finite list of precisely the checked and licensed directed
edges at one scope. The proof fields are erased during graph search. -/
structure FiniteRegisteredAliases (table : RegisteredAliases) (host : Host)
    (decls : VariableDeclarations scope) where
  edges : List LabelGraph.Edge
  exactEdge (first next : Nat) : (first, next) ∈ edges ↔ table.edge host decls first next

namespace FiniteRegisteredAliases

variable {table : RegisteredAliases} (finite : FiniteRegisteredAliases table host decls)

def symmetricEdges : List LabelGraph.Edge := finite.edges ++ finite.edges.map Prod.swap

theorem step_iff (first next : Nat) : LabelGraph.Step finite.symmetricEdges first next ↔
    table.edge host decls first next ∨ table.edge host decls next first := by
  simp only [LabelGraph.Step, symmetricEdges, List.mem_append, List.mem_map, finite.exactEdge]
  constructor
  · intro found
    rcases found with direct | ⟨⟨right, left⟩, listed, same⟩
    · exact .inl direct
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
      exact .inr listed
  · intro found
    rcases found with direct | reverse
    · exact .inl direct
    · exact .inr ⟨(next, first), reverse, rfl⟩

/-- Canonical representative of the witnessed conversion component,
including names which do not occur in the finite table. -/
def representative (start : Nat) : Nat := (LabelGraph.least finite.symmetricEdges start).val

theorem representative_iff (identity : RejectsIdentityConversions host) (live : Nonempty (context.At 0))
    (first next : Nat) : finite.representative first = finite.representative next ↔
    ScriptClassConversion (table.withScriptComputations host)
      (scriptClass (.name first : CutSource scope decls)) (scriptClass (.name next)) := by
  rw [table.nameConversion_iff identity live]
  have symmetric {a b : Nat} (step : LabelGraph.Step finite.symmetricEdges a b) :
      LabelGraph.Step finite.symmetricEdges b a :=
    (finite.step_iff b a).mpr ((finite.step_iff a b).mp step).symm
  constructor
  · intro equal
    have firstPath := (LabelGraph.least finite.symmetricEdges first).property
    have nextPath := (LabelGraph.least finite.symmetricEdges next).property
    change (LabelGraph.least finite.symmetricEdges first).val = (LabelGraph.least finite.symmetricEdges next).val at equal
    have common : LabelGraph.Walk finite.symmetricEdges first next :=
      firstPath.trans (LabelGraph.walk_reverse symmetric (equal.symm ▸ nextPath))
    exact common.lift id (fun step => .single ((finite.step_iff _ _).mp step))
  · intro converted
    have sameComponent : LabelGraph.Walk finite.symmetricEdges first next :=
      converted.lift id (fun step => .single ((finite.step_iff _ _).mpr step))
    exact LabelGraph.least_connected symmetric sameComponent

end FiniteRegisteredAliases

namespace ReadbackCollision

open PresheafNat (terminal fibrantNat)

private abbrev site := Telescope.empty terminal
private abbrev declarations := VariableDeclarations.default site

private def collidingHost : Host where
  lexical :=
    { conversions := ⟨fun _ _ => none⟩
      typeName _ _ := none
      termName _ _ :=
        some (.ofDecorated (.given (.given (fibrantNat.reindex ⟨fun _ => (), fun _ _ => rfl⟩))
          ⟨⟨fun point => ⟨point, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩))
      pathHead _ := none
      pathBoundary _ := none
      glueBoundary _ := none
      kanBoundary _ _ := none }
  name _ _ := none
  meaning _ _ _ := none
  extension := fun {_context} {_count} _ {_part} {_base} _ _ => none

private theorem collidingHost_rejectsIdentity : RejectsIdentityConversions collidingHost :=
  fun _ _ impossible => nomatch impossible

private def acceptedName (label : Nat) : CutSource site declarations := .name label

/-- The *entire* compiled cut-free syntax can agree while the two
accepted source names are separated even by symmetric conversion.
The missing datum is a witnessed source identification of names. -/
theorem literal_native_readback_not_faithful :
    ∃ host : Host, ∃ first next : CutSource site declarations, ∃ output : ParameterSurface site,
      compile host first = some output ∧ compile host next = some output ∧ output.CutFreeSyntax ∧
      ¬ ScriptClassConversion (scriptComputationsWithEmpty host) (scriptClass first) (scriptClass next) := by
  let first := acceptedName 7
  let next := acceptedName 8
  obtain ⟨reading, accepted⟩ : ∃ reading, eliminate collidingHost first = some reading := ⟨_, rfl⟩
  have same : eliminate collidingHost next = some reading := accepted
  obtain ⟨output, compilation, free, _, _⟩ := compile_exact (eliminate_reflects collidingHost first reading accepted)
  refine ⟨collidingHost, first, next, output, compilation, ?_, free, ?_⟩
  · simpa only [compile, same, accepted] using compilation
  · exact fun converted => (by decide : (7 : Nat) ≠ 8)
      ((scriptNameConversion_iff collidingHost_rejectsIdentity ⟨()⟩ 7 8).mp converted)

private def onlyEightToSeven : RegisteredAliases where
  allows _ _ first next := first = 8 ∧ next = 7

/-- A witnessed edge repairs the intended pair of names. A third
name with literally the same output still has no source conversion
to that pair. -/
theorem licensed_name_conversion :
    ScriptClassConversion (onlyEightToSeven.withScriptComputations collidingHost)
      (scriptClass (acceptedName 8)) (scriptClass (acceptedName 7)) ∧
    ¬ ScriptClassConversion (onlyEightToSeven.withScriptComputations collidingHost)
      (scriptClass (acceptedName 8)) (scriptClass (acceptedName 9)) ∧
    compile collidingHost (acceptedName 8) = compile collidingHost (acceptedName 9) := by
  refine ⟨?_, ?_, rfl⟩
  · apply (onlyEightToSeven.nameConversion_iff collidingHost_rejectsIdentity ⟨()⟩ 8 7).mpr
    exact .single (.inl ⟨⟨rfl, rfl⟩, .alias (by decide) (.name rfl) (.name rfl) rfl⟩)
  · intro converts
    have path := (onlyEightToSeven.nameConversion_iff collidingHost_rejectsIdentity ⟨()⟩ 8 9).mp converts
    have excludesNine {a b : Nat} (steps : ReductionPath
        (fun x y => onlyEightToSeven.edge collidingHost declarations x y ∨
          onlyEightToSeven.edge collidingHost declarations y x) a b) (start : a ≠ 9) : b ≠ 9 := by
      induction steps with
      | refl => exact start
      | more edge _ ih =>
        apply ih
        rcases edge with forward | reverse
        · rw [forward.1.2]
          decide
        · rw [reverse.1.1]
          decide
    exact excludesNine path (by decide) rfl

end ReadbackCollision

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
