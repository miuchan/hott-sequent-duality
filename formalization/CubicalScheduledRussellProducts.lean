import ReadyCutRooted
import CubicalRussellDecoding
import CubicalPresheafSigmaBaseChange
import CubicalPresheafPiBaseChange

namespace NatCubical.Glue.Sections.ScheduledRussellProducts

universe u

open Russell (decodeFibrant)

variable {context : Presheaf.{0}}

abbrev Small (context : Presheaf.{0}) := Fibrant.{0,u} context

private abbrev Codomain (domain : Small.{u} context) :=
  Fibrant.{u,u} domain.family.total

/-- The second field is checked over the actual completed domain, whose
value is recovered from the first graph with a certificate. -/
structure Fields (context : Presheaf.{0}) where
  domain : ReadyCuts.Rooted (Small.{u} context)
  codomain : ReadyCuts.Rooted (Codomain domain.canonical)

inductive Former
  | pi
  | sigma

def form : Former → (domain : Small.{u} context) → Codomain domain → Small.{u} context
  | .pi, domain, codomain => domain.pi codomain
  | .sigma, domain, codomain => domain.sigma codomain

private theorem form_cast (former : Former) {original next : Small.{u} context} (same : original = next)
    (codomain : Codomain original) :
    form former next (cast (congrArg Codomain same) codomain) = form former original codomain := by
  cases same
  rfl

def compile (former : Former) (fields : Fields.{u} context) : ReadyCuts.Rooted (Small.{u} context) :=
  fields.domain.certified.map₂ fields.codomain fun domain codomain =>
    form former domain.val (cast (congrArg Codomain domain.property.symm) codomain)

theorem compile_canonical (former : Former) (fields : Fields.{u} context) :
    (compile former fields).canonical = form former fields.domain.canonical fields.codomain.canonical := by
  unfold compile
  rw [ReadyCuts.Rooted.canonical_map₂]
  exact form_cast former fields.domain.certified.canonical.property.symm _

def codeGraph (former : Former) (fields : Fields.{u} context) :
    ReadyCuts.Rooted (Map context russellUniverse.{u}) :=
  (compile former fields).map Fibrant.classify

def decodedGraph (former : Former) (fields : Fields.{u} context) : ReadyCuts.Rooted (Small.{u} context) :=
  (codeGraph former fields).map decodeFibrant

theorem decodedGraph_canonical (former : Former) (fields : Fields.{u} context) :
    (decodedGraph former fields).canonical = form former fields.domain.canonical fields.codomain.canonical := by
  simp only [decodedGraph, codeGraph, ReadyCuts.Rooted.canonical_map, compile_canonical,
    Russell.decodeFibrant_classify]

def cut (former : Former) (fields : Fields.{u} context)
    {result : Type (u+1)} (body : ReadyCuts.Rooted (Small.{u} context → result)) : ReadyCuts.Rooted result :=
  (decodedGraph former fields).map₂ body (fun actual continuation => continuation actual)

theorem cut_terminal (former : Former) (fields : Fields.{u} context)
    {result : Type (u+1)} (body : ReadyCuts.Rooted (Small.{u} context → result))
    {state : ReadyCuts.State (cut former fields body).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (cut former fields body).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := cut former fields body
    (state.values graph.root).map (cast graph.resultType) =
      some (body.canonical (form former fields.domain.canonical fields.codomain.canonical)) := by
  apply ((cut former fields body).terminal_value reachable terminal).trans
  apply congrArg some
  simp only [cut, ReadyCuts.Rooted.canonical_map₂, decodedGraph_canonical]

variable {new : Presheaf.{0}}

private def domainPull (fields : Fields.{u} context) (change : Map new context) :
    ReadyCuts.Rooted (Small.{u} new) :=
  fields.domain.map (fun domain => domain.reindex change)

private theorem domainPull_canonical (fields : Fields.{u} context) (change : Map new context) :
    (domainPull fields change).canonical = fields.domain.canonical.reindex change :=
  ReadyCuts.Rooted.canonical_map _ _

def Fields.pull (fields : Fields.{u} context) (change : Map new context) : Fields.{u} new where
  domain := domainPull fields change
  codomain := fields.codomain.map fun family =>
    cast (congrArg Codomain (domainPull_canonical fields change).symm)
      (family.reindex (fields.domain.canonical.family.reindexFamilyMap change).value)

theorem decodedGraph_after_pull (former : Former) (fields : Fields.{u} context) (change : Map new context) :
    (decodedGraph former (fields.pull change)).canonical =
      form former (fields.domain.canonical.reindex change)
        (fields.codomain.canonical.reindex (fields.domain.canonical.family.reindexFamilyMap change).value) := by
  rw [decodedGraph_canonical]
  unfold Fields.pull
  dsimp only
  rw [ReadyCuts.Rooted.canonical_map]
  exact form_cast former (domainPull_canonical fields change).symm _

/-- Recompute the sum after reindexing its actual typed inputs, or pull
the completed decoded code back. The records, including Kan, are equal. -/
theorem decodedSigma_pull (fields : Fields.{u} context) (change : Map new context) :
    (decodedGraph .sigma (fields.pull change)).canonical = ((decodedGraph .sigma fields).canonical).reindex change := by
  rw [decodedGraph_after_pull, decodedGraph_canonical]
  exact fields.domain.canonical.sigma_reindex fields.codomain.canonical change

/-- For the product use the exact Cartesian comparison preserving Kan
and pointwise application, between the two actual decoded presentations. -/
def decodedPi_pull (fields : Fields.{u} context) (change : Map new context) :
    FibrantIso (decodedGraph .pi (fields.pull change)).canonical ((decodedGraph .pi fields).canonical.reindex change) := by
  rw [decodedGraph_after_pull, decodedGraph_canonical]
  exact fields.domain.canonical.pi_reindexIso fields.codomain.canonical change

end NatCubical.Glue.Sections.ScheduledRussellProducts
