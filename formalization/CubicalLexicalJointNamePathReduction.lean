import CubicalLexicalAnchoredNames
import CubicalLexicalDirectLostEndpointSelection

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource

variable {parameters : Presheaf.{0}} (names : AnchoredNames parameters) (host : Host)
variable (catalogue : LostEndpointCatalogue)
variable (profile : PrincipalSelectionProfile (names.install host))
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

/-- The actual contextual relation uses both forms of cut repair over
one host, together with the underlying selected computation rules. -/
def jointRules : RootRelation :=
  ⟨fun first next => (names.eraseRules host).moves first next ∨
    (catalogue.contextualRules profile).moves first next⟩

def jointSelector (tests : names.ParameterTests) : RootSelector (names.jointRules host catalogue profile) where
  next source :=
    (((names.selector host tests).next source).map fun found => ⟨found.val, .inl found.property⟩).orElse fun _ =>
      ((catalogue.contextualSelector profile).next source).map fun found => ⟨found.val, .inr found.property⟩
  exhausted first rejected next move := by
    cases selected : (names.selector host tests).next first with
    | some found => simp [selected] at rejected
    | none =>
      have missing : (catalogue.contextualSelector profile).next first = none := by simpa [selected] using rejected
      exact move.elim ((names.selector host tests).exhausted first selected next)
        ((catalogue.contextualSelector profile).exhausted first missing next)

theorem jointSound (stable : CarrierConversions host.lexical.conversions) :
    RootSound (names.jointRules host catalogue profile) (names.install host) := by
  intro _ _ _ _ _ _ root
  rcases root with anchored | selected | endpoint
  · exact names.eraseRules_sound stable anchored
  · exact profile.selectedAscription_sound selected
  · exact (catalogue.recovered_sound profile endpoint).sound

/-- Name chains strictly shrink. The other rules weakly decrease
the same structural rank; at a tie the old relation is well-founded. -/
theorem jointStrongNormalization :
    WellFounded (fun next first : CutSource scope decls => ContextStep (names.jointRules host catalogue profile) first next) := by
  let structural := Prod.lex Nat.lt_wfRel Nat.lt_wfRel
  let prior : WellFoundedRelation (CutSource scope decls) :=
    ⟨fun next first => ContextStep (catalogue.contextualRules profile) first next,
      catalogue.contextual_stronglyNormalizing profile⟩
  refine Subrelation.wf ?_ (InvImage.wf (fun term => (term.lexRank, term)) (Prod.lex structural prior).wf)
  intro next first move
  rcases ContextStep.splitRootUnion (left := names.eraseRules host)
    (right := catalogue.contextualRules profile) move with anchored | selected
  · exact .left _ _ (LexRankLt.toProdLex (.inl (anchored.decreases (names.eraseRules_decrease host))))
  · rcases profile.lostNamedEndpoints_weakRank (catalogue.contextual_mapped profile selected) with rank | same
    · exact .left _ _ rank.toProdLex
    · change Prod.Lex structural.rel prior.rel (next.lexRank, next) (first.lexRank, first)
      rw [same]
      exact .right _ selected

/-- Normalize with one traversal of the actual contextual selectors.
The returned path can interleave both cut rules in any term position. -/
def jointNormalize (tests : names.ParameterTests) (source : CutSource scope decls) :
    FinishedReduction (names.jointRules host catalogue profile) source :=
  (names.jointStrongNormalization (scope := scope) (decls := decls) host catalogue profile).fix
    (C := fun term => FinishedReduction (names.jointRules host catalogue profile) term)
    (fun term descend =>
      let chooser := names.jointSelector host catalogue profile tests
      match found : chooser.locate term with
      | none => ⟨term, .refl _, (chooser.locate_none_iff term).mp found⟩
      | some next =>
        let rest := descend next.val next.property
        ⟨rest.normal, .more next.property rest.path, rest.terminal⟩) source

theorem jointNormalize_readback (stable : CarrierConversions host.lexical.conversions)
    (tests : names.ParameterTests) (source : CutSource scope decls) (receiver : Conversions) :
    (compile (names.install host) (names.jointNormalize host catalogue profile tests source).normal).bind
      (ParameterSurface.infer receiver) =
    (compile (names.install host) source).bind (ParameterSurface.infer receiver) := by
  rw [observe_compiled, observe_compiled]
  exact ((names.jointNormalize host catalogue profile tests source).path.toEquality
    (names.jointSound host catalogue profile stable)).observe_eq.symm

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames
