import CubicalLexicalAnchoredEndpointSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct

open CutSource
open BoundSides (Dimension)
open DependentPaths (endpointSite)
open Lexical (SubstitutionContext)
open SimpleFunctions (ReductionPath)

variable {parameters : Presheaf.{0}} {names : AnchoredNames parameters} {host : Host}
variable {context : Presheaf.{0}} {scope : Telescope context count} {decls : VariableDeclarations scope}

private def namedTarget : (term : CutSource scope decls) → Option {label : Nat // term = .name label}
  | .name label => some ⟨label, rfl⟩
  | _ => none

private theorem namedTarget_present {term : CutSource scope decls} {label : Nat} (same : term = .name label) :
    namedTarget term = some ⟨label, same⟩ := by
  subst term
  rfl

namespace CutSource.LostEndpointProposal

variable {bare : CutSource scope decls} (proposal : LostEndpointProposal bare)

def ascribedBeta : CutSource scope decls :=
  .cut (SubstitutionContext.singleDimension decls proposal.position) (.ascribeBuilt proposal.family proposal.line)

def endpointLower (label : Nat) : Nat := if proposal.side then proposal.lowerName else label

def endpointUpper (label : Nat) : Nat := if proposal.side then label else proposal.upperName

/-- Replace the selected end of an actual scoped proposal. This
record keeps the looked-up formation and the entire checked fork. -/
structure RecheckedEnd (host : Host) (written : Expr .formation count scope.dimensionCount) (label : Nat) where
  goal : ExpectedType context
  checked : Forms host scope decls written ⟨goal, none⟩
  fork : CheckedEndpointFork host proposal.ascribedBeta (.ascribeBuilt written (.name label))

private def RecheckedEnd.spelling {host : Host} {written : Expr .formation count scope.dimensionCount} {label : Nat}
    (endAt : proposal.RecheckedEnd host written label) (goal : ExpectedType context) (same : endAt.goal = goal) :
    EndpointSpelling host proposal.ascribedBeta goal :=
  ⟨written, ⟨label, _, endAt.fork, .refl _⟩,
    ⟨none, (congrArg (fun expected => Forms host scope decls written ⟨expected, none⟩) same).mp endAt.checked⟩⟩

/-- Run both actual endpoint checks, then recheck the written endpoint
type. No previously computed semantic endpoint fork is consumed. -/
def recheckEnd (profile : PrincipalSelectionProfile host)
    (written : Expr .formation count scope.dimensionCount) (label : Nat) :
    Option (proposal.RecheckedEnd host written label) :=
  match profile.kan.generators scope with
  | none => none
  | some generators =>
    if endpoint : endpointTest generators (WrittenPosition.ofScoped scope proposal.position) proposal.side = true then
      match checkDeclaredPath host proposal.family (.name (proposal.endpointLower label)) (.name (proposal.endpointUpper label))
          proposal.line with
      | none => none
      | some checked =>
        let goal : ExpectedType context :=
          ⟨_, .pull checked.ambient.expected.form (endpointSite context proposal.side)⟩
        match profile.kan.tests.checkAnnotation scope decls written goal with
        | some ⟨none, formed⟩ =>
          let atEnd := (endpointTest_exact generators _ _).mp endpoint
          let path := checkedDeclaredPathFork checked.familyAt checked.lowAt checked.highAt checked.bodyAt checked.boundary
            proposal.position proposal.side atEnd formed
          have chosen : (if proposal.side then (.name (proposal.endpointUpper label) : CutSource scope decls)
              else .name (proposal.endpointLower label)) = .name label := by
            cases side : proposal.side <;> simp [endpointLower, endpointUpper, side]
          have fork : CheckedEndpointFork host proposal.ascribedBeta (.ascribeBuilt written (.name label)) :=
            (congrArg (CutSource.ascribeBuilt written) chosen) ▸ path
          some ⟨goal, formed, fork⟩
        | _ => none
    else none

theorem recheckEnd_present (profile : PrincipalSelectionProfile host)
    (written : Expr .formation count scope.dimensionCount) (label : Nat)
    {generators : FiniteGenerators context} (available : profile.kan.generators scope = some generators)
    (atEnd : Geometry.AtEndpoint (WrittenPosition.ofScoped scope proposal.position) proposal.side)
    (checked : CheckedDeclaredPath host proposal.family (.name (decls := decls) (proposal.endpointLower label))
      (.name (proposal.endpointUpper label)) proposal.line)
    (formed : Forms host scope decls written
      ⟨⟨_, .pull checked.ambient.expected.form (endpointSite context proposal.side)⟩, none⟩) :
    (proposal.recheckEnd profile written label).isSome = true := by
  have seen := (endpointTest_exact generators _ _).mpr atEnd
  have checkedType := profile.kan.tests.checkAnnotation_complete (⟨none, formed⟩ : AnnotationAt host scope decls written _)
  simp only [recheckEnd, available, dite_eq_left seen, checkDeclaredPath_complete checked, checkedType, Option.isSome_some]

end CutSource.LostEndpointProposal

namespace AnchoredNames

variable (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue) (profile : PrincipalSelectionProfile (names.install host))
variable (offers : IdentityCatalogue) (tests : names.ParameterTests)

/-- A recipe refers to the actual checked anchored root, and an ordinary
raw proposal in the lost-endpoint catalogue at its immediate cut body.
It contains neither a canonical merge nor a separate conversion proof. -/
structure EndpointMergeRecipe (source : CutSource scope decls) where
  written : Expr .formation count scope.dimensionCount
  bare : CutSource scope decls
  anchorLabel : Nat
  sourceEq : source = .ascribeBuilt written (.name anchorLabel)
  anchor : names.EraseRoot host (.ascribeBuilt written bare) (.ascribeBuilt written (.name anchorLabel))
  proposal : LostEndpointProposal bare
  listed : proposal ∈ catalogue bare

namespace EndpointMergeRecipe

variable {source : CutSource scope decls}
variable (recipe : names.EndpointMergeRecipe host catalogue source)

/-- The finite host checks reconstruct both competing named endpoints
of one declared Path. A merge is offered only at the canonical outer
spelling. The original converted edge is produced from the actual
anchored step, proper recovered step, and optional identity erasure. -/
def build (goals : AscriptionGoalTests (names.install host)) :
    Option (EndpointMergeTicket (names.repairedRules host catalogue profile offers tests) (names.install host) source) := do
  let picked ← (recipe.proposal.check profile).attach
  let named ← (namedTarget picked.val.val).map ULift.up
  let label := named.down.val
  let left ← recipe.proposal.recheckEnd profile recipe.written recipe.anchorLabel
  let right ← recipe.proposal.recheckEnd profile recipe.written label
  have agrees : right.goal = left.goal := congrArg Lexical.TypeReading.expected
    (Option.some.inj (right.checked.accepts.symm.trans left.checked.accepts))
  let first := left.spelling recipe.proposal left.goal rfl
  let next := right.spelling recipe.proposal left.goal agrees
  let least := leastWrittenAnnotation ⟨recipe.written, first.annotation⟩ (goals decls left.goal)
  if canonical : writtenFormationRank recipe.written = writtenFormationRank least.selected.1 then
    let original := names.repairedRules host catalogue profile offers tests
    have code := writtenFormationRank_inj canonical
    have sourceShape : source = first.canonicalTerm least :=
      recipe.sourceEq.trans (congrArg (fun type => CutSource.ascribeBuilt type (.name recipe.anchorLabel)) code)
    have rightShape : (.ascribeBuilt recipe.written (.name label) : CutSource scope decls) = next.canonicalTerm least :=
      congrArg (fun type => CutSource.ascribeBuilt type (.name label)) code
    have leftShape := recipe.sourceEq.symm.trans sourceShape
    have recovered : (catalogue.recoveredRules profile).moves recipe.bare (.name label) :=
      ⟨recipe.proposal, recipe.listed, picked.val, picked.property, named.down.property⟩
    have back : SourceConversion original (.ascribeBuilt recipe.written (.name recipe.anchorLabel))
        (.ascribeBuilt recipe.written recipe.bare) :=
      .single (.inr (.root (.inl (.inl recipe.anchor))))
    have forward : SourceConversion original (.ascribeBuilt recipe.written recipe.bare)
        (.ascribeBuilt recipe.written (.name label)) :=
      .single (.inl (.ascribeBuilt _ (.root (.inl (.inr (.inr recovered))))))
    have witnessed : SourceConversion original (first.canonicalTerm least) (next.canonicalTerm least) :=
      (congrArg (fun term => SourceConversion original (first.canonicalTerm least) term) rightShape).mp
        ((congrArg (fun term => SourceConversion original term (.ascribeBuilt recipe.written (.name label)))
          leftShape).mp (back.trans forward))
    let shifted := fun ticket : EndpointMergeTicket original (names.install host) (first.canonicalTerm least) =>
      (congrArg (EndpointMergeTicket original (names.install host)) sourceShape.symm).mp ticket
    match profile.selectedAscriptionSelector.next next.term with
    | some erased =>
      have drops := (LostEndpointProposal.selectedErasure profile erased.property).2
      have last : SourceConversion original (.ascribeBuilt recipe.written (.name label)) (.name label) :=
        .single (.inl (.root (.inl (.inr (.inl
          (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl drops)))))))))
      have converts : SourceConversion original (first.canonicalTerm least) (.name label) :=
        (congrArg (fun term => SourceConversion original term (.name label)) leftShape).mp
          (back.trans (forward.trans last))
      some (shifted (.bare first next least drops converts))
    | none => (EndpointMergeTicket.tryAscribed first next least witnessed).map shifted
  else none

/-- A recovered bare target gives a selectable ticket whenever both
actual endpoint checks succeed and the source spelling is already
canonical. A bare contraction takes precedence over lowering a label. -/
theorem build_present (goals : AscriptionGoalTests (names.install host))
    {picked : {target : CutSource scope decls // LostNamedEndpointRoot profile recipe.bare target}}
    (recovered : recipe.proposal.check profile = some picked) {label : Nat} (named : picked.val = .name label)
    {left : recipe.proposal.RecheckedEnd (names.install host) recipe.written recipe.anchorLabel}
    {right : recipe.proposal.RecheckedEnd (names.install host) recipe.written label}
    (leftAt : recipe.proposal.recheckEnd profile recipe.written recipe.anchorLabel = some left)
    (rightAt : recipe.proposal.recheckEnd profile recipe.written label = some right)
    (canonical : (leastWrittenAnnotation ⟨recipe.written, ⟨none, left.checked⟩⟩ (goals decls left.goal)).selected.1 = recipe.written)
    (decrease : IdentityAscriptionRoot (names.install host) (.ascribeBuilt recipe.written (.name (decls := decls) label))
      (.name label) ∨ label < recipe.anchorLabel) :
    (build names host catalogue profile offers tests recipe goals).isSome = true := by
  have rank := congrArg writtenFormationRank canonical.symm
  simp only [build, Option.attach_eq_some _ ⟨picked, recovered⟩, Option.bind_eq_bind, Option.bind_some,
    namedTarget_present named, Option.map_some, leftAt, rightAt]
  split
  · split
    · rfl
    · rename_i absent
      rcases decrease with identity | lower
      · exact (profile.selectedAscriptionSelector.exhausted (.ascribeBuilt recipe.written (.name label)) absent _
          (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl identity))))).elim
      · simp only [EndpointMergeTicket.tryAscribed]
        split
        · rfl
        · rename_i rejected
          exact (rejected lower).elim
  · rename_i rejected
    exact (rejected rank).elim

end EndpointMergeRecipe

/-- Lists of raw checked-peak recipes at actual scoped occurrences. -/
abbrev EndpointMergeRecipeCatalogue :=
  ∀ {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {ds : VariableDeclarations s}
    (source : CutSource s ds), List (names.EndpointMergeRecipe host catalogue source)

namespace EndpointMergeRecipeCatalogue

variable (rows : names.EndpointMergeRecipeCatalogue host catalogue)
variable (goals : AscriptionGoalTests (names.install host))

def tickets : EndpointMergeCatalogue (names.repairedRules host catalogue profile offers tests) (names.install host) :=
  fun source => (rows source).filterMap (fun recipe => EndpointMergeRecipe.build names host catalogue profile offers tests recipe goals)

theorem mem_tickets {source : CutSource scope decls}
    {ticket : EndpointMergeTicket (names.repairedRules host catalogue profile offers tests) (names.install host) source} :
    ticket ∈ tickets names host catalogue profile offers tests rows goals source ↔
      ∃ recipe ∈ rows source, EndpointMergeRecipe.build names host catalogue profile offers tests recipe goals = some ticket :=
  List.mem_filterMap

theorem selector_present {source : CutSource scope decls} {recipe : names.EndpointMergeRecipe host catalogue source}
    (listed : recipe ∈ rows source)
    (built : (EndpointMergeRecipe.build names host catalogue profile offers tests recipe goals).isSome = true) :
    ((EndpointMergeCatalogue.selector (tickets names host catalogue profile offers tests rows goals)).next source).isSome = true := by
  obtain ⟨ticket, returned⟩ := Option.isSome_iff_exists.mp built
  have available := (mem_tickets names host catalogue profile offers tests rows goals).mpr ⟨recipe, listed, returned⟩
  cases selected : (EndpointMergeCatalogue.selector (tickets names host catalogue profile offers tests rows goals)).next source with
  | none =>
    have absent := (EndpointMergeCatalogue.selector_next_absent
      (tickets names host catalogue profile offers tests rows goals) source).mp selected
    rw [absent] at available
    exact (List.not_mem_nil available).elim
  | some _ => rfl

end EndpointMergeRecipeCatalogue

end AnchoredNames

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct
