import CubicalDependentPiSigmaJudgements

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentRussell

open BoundSides (CubeSub)
open ScheduledRussellProducts (Small)
open FormationCompiler (Comparison Derivation)
open DependentPiSigma (Section)
open Russell (decodeFibrant decodeFibrant_classify classify_decodeFibrant decodeFibrant_reindex)

/-- A small type's Russell introduction is a code section in the
large universe. It leaves the predicative small term judgement intact. -/
def quote {context : Presheaf.{0}} {type : Small context} (_formed : Derivation context type) :
    Map context russellUniverse.{0} :=
  type.classify

def form {context : Presheaf.{0}} (code : Map context russellUniverse.{0}) :
    Derivation context (decodeFibrant code) :=
  .universeTerm code

theorem reuse_quote {context : Presheaf.{0}} {type : Small context} (formation : Derivation context type) :
    decodeFibrant (quote formation) = type :=
  decodeFibrant_classify type

theorem quote_reuse {context : Presheaf.{0}} (code : Map context russellUniverse.{0}) :
    quote (form code) = code :=
  classify_decodeFibrant code

/-- Interpret the actual section of a checked carrier type as a whole
natural Russell code. No separate family is chosen at the query cube. -/
def observe {context : Presheaf.{0}} {carrier : Small context} (term : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) : Map context russellUniverse.{0} :=
  term.member.thenMap meaning

def selected {context : Presheaf.{0}} {carrier : Small context} (term : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) : Small context :=
  decodeFibrant (observe term meaning)

def selectedFormation {context : Presheaf.{0}} {carrier : Small context} (term : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) : Derivation context (selected term meaning) :=
  form (observe term meaning)

theorem quote_substitute {context localContext : Presheaf.{0}} {type : Small context} (formation : Derivation context type)
    (change : Map localContext context) :
    quote (.pull formation change) = change.thenMap (quote formation) := by
  apply Map.equal_of_apply_eq
  intro d site
  change (type.reindex change).reindex (nameMap site) = type.reindex (nameMap (change.apply site))
  rw [type.reindex_compose, nameMap_natural]

theorem reuse_substitute {context localContext : Presheaf.{0}} (code : Map context russellUniverse.{0})
    (change : Map localContext context) :
    decodeFibrant (change.thenMap code) = (decodeFibrant code).reindex change :=
  (decodeFibrant_reindex code change).symm

theorem observe_substitute {context localContext : Presheaf.{0}} {carrier : Small context}
    {localCarrier : Small localContext} {change : Map localContext context}
    (comparison : Comparison localCarrier carrier change) (term : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) :
    observe (Section.recover comparison (term.along change)) (comparison.map.value.thenMap meaning) =
      change.thenMap (observe term meaning) := by
  apply Map.equal_of_apply_eq
  intro d site
  exact congrArg meaning.apply (Section.recover_value comparison (term.along change) site)

theorem selected_substitute {context localContext : Presheaf.{0}} {carrier : Small context}
    {localCarrier : Small localContext} {change : Map localContext context}
    (comparison : Comparison localCarrier carrier change) (term : Section carrier)
    (meaning : Map carrier.family.total russellUniverse.{0}) :
    selected (Section.recover comparison (term.along change)) (comparison.map.value.thenMap meaning) =
      (selected term meaning).reindex change :=
  (congrArg decodeFibrant (observe_substitute comparison term meaning)).trans
    (reuse_substitute (observe term meaning) change)

section Scheduling

variable {context : Presheaf.{0}} {codes : Map context russellUniverse.{0}}
variable {d : Nat} {site : context.At d}

structure Read (codes : Map context russellUniverse.{0}) (site : context.At d) where
  actual : RussellCode.{0} d
  formation : Derivation (representable d) actual
  exact : actual = codes.apply site

private def nameFormation (code : RussellCode.{0} d) : Derivation (representable d) code :=
  (decodeFibrant_classify code) ▸ .universeTerm code.classify

/-- Read, name and form the actual code selected by the source graph.
The very same code is the local type at the generic cube. -/
def compile (codes : Map context russellUniverse.{0}) (graph : ReadyCuts.Rooted (CertifiedEnv site)) :
    ReadyCuts.Rooted (Read codes site) :=
  graph.lift.map fun input =>
    let actual := codes.apply input.down.val
    ⟨actual, nameFormation actual, congrArg codes.apply input.down.property⟩

theorem compile_terminal (codes : Map context russellUniverse.{0}) (graph : ReadyCuts.Rooted (CertifiedEnv site))
    {state : ReadyCuts.State (compile codes graph).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (compile codes graph).program) state)
    (finished : ReadyCuts.Terminal state) :
    let result := compile codes graph
    ((state.values result.root).map (cast result.resultType)).map Read.actual = some (codes.apply site) := by
  intro result
  rw [result.terminal_value reached finished, Option.map_some, result.canonical.exact]
  rfl

theorem read_restrict (original : Read codes site) (sub : CubeSub d e) :
    original.actual.reindex (cubeMap sub) = codes.apply (context.restrict site sub) :=
  (congrArg (fun code : RussellCode.{0} d => code.reindex (cubeMap sub)) original.exact).trans
    (codes.natural site sub)

end Scheduling

end NatCubical.Glue.Sections.ReflectedTelescope.DependentRussell
