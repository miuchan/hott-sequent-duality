import CubicalSignatureDeclarativeRaw

namespace NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Source

open LedgerIteration ConstructorCharts ScheduledTarget
open Signature

universe m

variable {J : SortCategory.{m,m}} {S : DirectedStages.{m}} {C : DiagramChain.{m,m,m,m} S J}
  {sig : Signature J}

/-- Forget just the expression types and guard certificates of the
    full typed domain-and-law presentation. Actual external branches,
    input positions, and all written observations are retained. -/
def erase (written : Presentation sig) : Source sig where
  arguments op := Telescope.erase (written.domains.context op)
  IndexLaw := written.IndexLaw
  index name := let eq := written.indexEquation name; ⟨eq.op, eq.face, eq.project, Expr.erase eq.result⟩
  Cell := written.Identity
  cell := written.cell
  dimension := written.dimension
  endpoint name side := Expr.erase ((written.identity name).endpoint side)

/-- Every existing consequent-law presentation with licensed dependent
    prefixes has a certificate over its own raw erasure. -/
def certifyErasure (written : Presentation sig)
    (prefixes : ∀ op, PrefixTyped C written.domains (written.domains.context op))
    (typed : ConsequentLaws.Typed (C := C) written) : (erase written).Certificate C where
  domains := written.domains
  reads op := Telescope.reads_erasure (written.domains.context op)
  prefixes := prefixes
  index name := ⟨(written.indexEquation name).result, Expr.reads_erasure _, typed (.index name)⟩
  dimension name := (written.identity name).dimension
  face name side := ⟨(written.identity name).endpoint side, Expr.reads_erasure _, typed (.endpoint name side)⟩

theorem lower_certifyErasure (written : Presentation sig)
    (prefixes : ∀ op, PrefixTyped C written.domains (written.domains.context op))
    (typed : ConsequentLaws.Typed (C := C) written) :
    (certifyErasure written prefixes typed).lower = written := by
  cases written
  rfl

namespace Certificate

variable {source : Source sig} (cert : source.Certificate C)

/-- Compilation preserves the complete source package, including every
    actual dependent telescope and both sides of each cell. -/
theorem erase_lower : erase cert.lower = source := by
  cases source with
  | mk arguments indices index cells subjects dimensions endpoints =>
    have argumentEq : (erase cert.lower).arguments = arguments := funext fun op =>
      ((Telescope.reads_iff_erasure).mp (cert.reads op)).symm
    have indexEq : (fun i d name => (erase cert.lower).index (i := i) (d := d) name) =
        (fun i d name => @index i d name) := by
      funext i d name
      exact congrArg (fun code => { (@index i d name) with rhs := code })
        ((Expr.reads_iff_erasure).mp (cert.index name).reads).symm
    have endpointEq : (erase cert.lower).endpoint = endpoints := by
      funext name side
      exact ((Expr.reads_iff_erasure).mp (cert.face name side).reads).symm
    let make (args : ∀ op : sig.Operation, Telescope sig (sig.head op).inputs)
        (laws : ∀ i d, indices i d → RawEquation sig i d)
        (ends : ∀ cell : cells, Bool → Expr sig (sig.head (subjects cell)).inputs.scope) : Source sig :=
      ⟨args, indices, fun {i d} => laws i d, cells, subjects, dimensions, ends⟩
    change make (erase cert.lower).arguments (fun i d name => (erase cert.lower).index (i := i) (d := d) name)
      (erase cert.lower).endpoint = make arguments (fun i d name => @index i d name) endpoints
    exact (congrArg (fun args => make args (fun i d name => (erase cert.lower).index (i := i) (d := d) name) (erase cert.lower).endpoint) argumentEq).trans
      ((congrArg (fun laws => make arguments laws (erase cert.lower).endpoint) indexEq).trans
        (congrArg (make arguments (fun i d name => @index i d name)) endpointEq))

local notation "Decoded" => cert.lower

/-- At an actual row, the canonical value computes the original raw
    expression, whose read derivation remains attached. -/
theorem canonical_source_computes (base : Diagram.{m,m,m} J) {i d} (law : (Decoded).Law i d)
    (row : ((Decoded).model C base).Row ((Decoded).equation law).op) :
    let eq := (Decoded).equation law
    Expr.Reads (cert.original law) eq.result ∧
      DemandTerm.Eval ((Decoded).model C base) (fun slot => ((Decoded).model C base).input row slot)
        (eq.result.lower C) ((eq.lower C).observe (((Decoded).model C base).output row)) :=
  ⟨cert.reads_original law, ConsequentLaws.canonical_computes Decoded base cert.typed law row⟩

/-- Relative initiality over the literal raw seed against exact full
    interpretations of its original laws. -/
theorem original_seed_initial (base : Diagram.{m,m,m} J) {Y : Diagram.{m,m,m} J}
    (target : DemandInterpretation.{m,m,m,m,m,m,m,m,m} (sig.profile C) Y)
    (full : FullTarget target (cert.domains.templates C))
    (writtenLaws : (Decoded).RowsCompute target) (seed : DiagramMap base Y) :
    ∃ map : DiagramMap (ConsequentLaws.canonicalAt Decoded C base) Y,
      Nonempty (DemandInterpretation.Map ((Decoded).model C base) target map) ∧
      composeMap (ConsequentLaws.seedInclusion Decoded C base) map = seed ∧
      ∀ candidate : DiagramMap (ConsequentLaws.canonicalAt Decoded C base) Y,
        DemandInterpretation.Map ((Decoded).model C base) target candidate →
        composeMap (ConsequentLaws.seedInclusion Decoded C base) candidate = seed → candidate = map :=
  ConsequentLaws.initial_over_original_seed Decoded base cert.typed target full writtenLaws seed

variable {base : Diagram.{m,m,m} J} (display : cert.lower.DisplayedRules C base)

noncomputable def eliminate : SplitSection display.motive := display.eliminate cert.typed

/-- The actual source law is retained when every input is replaced by an
    expression evaluating to that slot, and computes at the observed
    output of the actual lifted row. -/
theorem displayed_source_law {i d} (law : (Decoded).Law i d)
    (row : ((Decoded).model C base).Row ((Decoded).equation law).op)
    {scope : DemandScope.{m,m,m} J} (env : scope.Env (ConsequentLaws.canonicalAt Decoded C base))
    (entries : Code.Substitution sig (sig.head ((Decoded).equation law).op).inputs.scope scope)
    (read : ∀ slot, DemandTerm.Eval ((Decoded).model C base) env ((entries slot).lower C)
      (((Decoded).model C base).input row slot)) :
    let eq := (Decoded).equation law
    let rows := display.methods.graphRows (display.eliminate_computes cert.typed)
    Expr.Reads (cert.original law) eq.result ∧
      DemandTerm.Eval display.methods.totalRows (env.map (cert.eliminate display).graph)
        ((eq.result.substitute entries).lower C) ((eq.lower C).observe (display.methods.totalRows.output (rows.row row))) :=
  ⟨cert.reads_original law, display.eliminate_written_law cert.typed law row env entries read⟩

end Certificate

end NatCubical.Glue.Sections.PrincipalMatching.DecodedConstructors.DeclarativeRaw.Source
