import CubicalPreparedPrincipalCoverage
import CubicalCanonicalObservedReduction
import CubicalLexicalDirectObservationHeads

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

open FormationCompiler (Derivation UnitalPullStep UnitMap)
open ScheduledRussellProducts (Small)
open LexicalRussell.Direct
open BoundSides (Dimension)
open NatCubical.SimpleFunctions (ReductionPath)

variable {c : Presheaf.{0}} {n : Nat} {scope : Telescope c n}

/-- The four observable connective heads, with an opaque supplied or
decoded leaf left opaque. -/
inductive SurfaceConnective where
  | opaque | pi | sigma | path | glue
  deriving DecidableEq

/-- The connective beneath the leading actual pullback spine. -/
def _root_.NatCubical.Glue.Sections.FormationCompiler.Derivation.surfaceConnective : {c : Presheaf.{0}} → {A : Small c} → Derivation c A → SurfaceConnective
  | _,_,.pi _ _ => .pi
  | _,_,.sigma _ _ => .sigma
  | _,_,.path _ _ => .path
  | _,_,.glue _ _ _ => .glue
  | _,_,.pull next _ => surfaceConnective next
  | _,_,.given _ | _,_,.universeTerm _ => .opaque

private def literalConnective {A : Small c} : Derivation c A → SurfaceConnective
  | .pi _ _ => .pi
  | .sigma _ _ => .sigma
  | .path _ _ => .path
  | .glue _ _ _ => .glue
  | _ => .opaque

private theorem connective_cast {A B : Small c} (same : A = B) (form : Derivation c A) :
    (cast (congrArg (Derivation c) same) form).surfaceConnective = form.surfaceConnective := by
  cases same
  rfl

private theorem connective_remove {old new : Presheaf.{0}} {A : Small old} {change : Map new old}
    (unit : UnitMap change) (form : Derivation old A) :
    (unit.remove form).surfaceConnective = form.surfaceConnective := by
  cases unit with
  | mk same equality =>
    cases same
    have actual := eq_of_heq equality
    subst change
    unfold UnitMap.remove
    apply connective_cast
    exact A.reindex_identity.symm

private theorem connective_step {A : Small c} {first next : Derivation c A}
    (move : UnitalPullStep first next) : first.surfaceConnective = next.surfaceConnective := by
  induction move with
  | fuse form first next =>
    symm
    unfold Derivation.fusedPull
    apply connective_cast
    exact (Fibrant.reindex_compose _ _ _).symm
  | unit form unit => exact (connective_remove unit form).symm
  | underPull _ _ nested => exact nested
  | _ => rfl

theorem _root_.NatCubical.Glue.Sections.FormationCompiler.Derivation.surfaceConnective_unital {A : Small c} (form : Derivation c A) :
    form.unital.surfaceConnective = form.surfaceConnective := by
  have follows {first next : Derivation c A} (moves : ReductionPath UnitalPullStep first next) :
      next.surfaceConnective = first.surfaceConnective := by
    induction moves with
    | refl => rfl
    | more edge _ tail => exact tail.trans (connective_step edge).symm
  exact follows (UnitalPullStep.reachesUnital form)

private theorem connective_rebuild {A : Small c} (form : Derivation c A)
    {out : Presheaf.{0}} (change : Map out c) :
    (form.rebuild change).tree.surfaceConnective = form.surfaceConnective := by
  induction form generalizing out with
  | pull _ _ nested => exact nested _
  | _ => rfl

private theorem literal_on_leaves {A : Small c} (form : Derivation c A)
    (leaves : form.leafPulls) : literalConnective form = form.surfaceConnective := by
  cases form with
  | pull inside _ =>
    cases inside <;> first | rfl | (change False at leaves; exact leaves.elim)
  | _ => rfl

private theorem literal_implies_connective {A : Small c} (form : Derivation c A)
    {kind : SurfaceConnective} (visible : literalConnective form = kind) (active : kind ≠ .opaque) :
    form.surfaceConnective = kind := by
  cases form with
  | pull => exact (active visible.symm).elim
  | _ => exact visible

theorem SurfaceReading.surfaceConnective_expose (read : SurfaceReading scope) :
    read.expose.formation.surfaceConnective = read.formation.surfaceConnective :=
  connective_rebuild read.formation (Map.identityMap c)

private theorem exposed_literal (read : SurfaceReading scope) :
    literalConnective read.expose.formation = read.formation.surfaceConnective :=
  (literal_on_leaves _ (read.formation.rebuild (Map.identityMap c)).leaves).trans read.surfaceConnective_expose

theorem SurfaceReading.same_surfaceConnective_of_unital {first next : SurfaceReading scope}
    (same : first.inferredMember.unital = next.inferredMember.unital) :
    first.formation.surfaceConnective = next.formation.surfaceConnective := by
  have normalized := congrArg (fun read : InferredMember c => read.formation.surfaceConnective) same
  exact first.formation.surfaceConnective_unital.symm.trans (normalized.trans next.formation.surfaceConnective_unital)

private theorem productShape_iff {A : Small c} (form : Derivation c A) :
    (∃ body, form.ordinaryEtaShape = .function body) ↔ form.surfaceConnective = .pi := by
  induction form with
  | pull _ _ nested => exact nested
  | _ => simp [Derivation.ordinaryEtaShape,Derivation.surfaceConnective]

private theorem sumShape_iff {A : Small c} (form : Derivation c A) :
    (∃ first next, form.ordinaryEtaShape = .pair first next) ↔ form.surfaceConnective = .sigma := by
  induction form with
  | pull _ _ nested => exact nested
  | _ => simp [Derivation.ordinaryEtaShape,Derivation.surfaceConnective]

theorem SurfaceReading.product_available_of_connective (read : SurfaceReading scope) :
    read.productHead.isSome = true ↔ read.formation.surfaceConnective = .pi :=
  read.productHead_available.trans (productShape_iff _)

theorem SurfaceReading.sum_available_of_connective (read : SurfaceReading scope) :
    read.sumHead.isSome = true ↔ read.formation.surfaceConnective = .sigma :=
  read.sumHead_available.trans (sumShape_iff _)

private theorem pathAtHead_available {A : Small c} {value : Section A}
    (position : WrittenPosition scope) (form : Derivation c A) (term : ParameterDecorated scope value) :
    (SurfaceReading.pathAtHead position form term).isSome = true ↔ literalConnective form = .path := by
  cases form <;> simp [SurfaceReading.pathAtHead,literalConnective]

private theorem unglueAtHead_available {A : Small c} {value : Section A}
    (form : Derivation c A) (term : ParameterDecorated scope value) :
    (SurfaceReading.unglueAtHead form term).isSome = true ↔ literalConnective form = .glue := by
  cases form <;> simp [SurfaceReading.unglueAtHead,literalConnective]

theorem SurfaceReading.path_available_of_connective (read : SurfaceReading scope)
    (position : WrittenPosition scope) :
    (read.pathApply position).isSome = true ↔ read.formation.surfaceConnective = .path := by
  unfold SurfaceReading.pathApply
  cases found : SurfaceReading.pathAtHead position read.formation read.term with
  | none =>
    exact (pathAtHead_available position _ _).trans (by rw [exposed_literal read])
  | some result =>
    have available : (SurfaceReading.pathAtHead position read.formation read.term).isSome = true := by rw [found]; rfl
    have visible := (pathAtHead_available position _ _).mp available
    exact ⟨fun _ => literal_implies_connective read.formation visible (by decide),fun _ => rfl⟩

theorem SurfaceReading.glue_available_of_connective (read : SurfaceReading scope) :
    read.unglue.isSome = true ↔ read.formation.surfaceConnective = .glue := by
  unfold SurfaceReading.unglue
  cases found : SurfaceReading.unglueAtHead read.formation read.term with
  | none =>
    exact (unglueAtHead_available _ _).trans (by rw [exposed_literal read])
  | some result =>
    have available : (SurfaceReading.unglueAtHead read.formation read.term).isSome = true := by rw [found]; rfl
    have visible := (unglueAtHead_available _ _).mp available
    exact ⟨fun _ => literal_implies_connective read.formation visible (by decide),fun _ => rfl⟩

/-- The direct/fallback split may change, but normalized agreement
does preserve the existence of all four actual surface heads. -/
theorem SurfaceReading.normalized_head_availability {first next : SurfaceReading scope}
    (same : first.inferredMember.unital = next.inferredMember.unital) (position : WrittenPosition scope) :
    (first.productHead.isSome = next.productHead.isSome) ∧
    (first.sumHead.isSome = next.sumHead.isSome) ∧
    ((first.pathApply position).isSome = (next.pathApply position).isSome) ∧
    (first.unglue.isSome = next.unglue.isSome) := by
  have heads := SurfaceReading.same_surfaceConnective_of_unital same
  refine ⟨Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
  · exact first.product_available_of_connective.trans (heads.symm ▸ next.product_available_of_connective.symm)
  · exact first.sum_available_of_connective.trans (heads.symm ▸ next.sum_available_of_connective.symm)
  · exact (first.path_available_of_connective position).trans (heads.symm ▸ (next.path_available_of_connective position).symm)
  · exact first.glue_available_of_connective.trans (heads.symm ▸ next.glue_available_of_connective.symm)

/-- Exposing after agreeing on the complete unital reading gives the
same actual rebuilt type, section, and formation. -/
theorem SurfaceReading.normalized_expose_eq {first next : SurfaceReading scope}
    (same : first.inferredMember.unital = next.inferredMember.unital) :
    (LexicalRussell.Direct.CutSource.unitalReading first).expose.inferredMember =
      (LexicalRussell.Direct.CutSource.unitalReading next).expose.inferredMember := by
  rw [Observation.expose_exact,Observation.expose_exact,LexicalRussell.Direct.CutSource.unitalReading_inferred,
    LexicalRussell.Direct.CutSource.unitalReading_inferred,same]

/-- A query at one checked target sees identical selected inputs if
both operands use the normalized exposure convention. -/
theorem SurfaceReading.normalized_expose_coerce_eq {first next : SurfaceReading scope} {A : Small c}
    (same : first.inferredMember.unital = next.inferredMember.unital) (registry : Conversions)
    (expected : Derivation c A) :
    (((LexicalRussell.Direct.CutSource.unitalReading first).expose.coerce registry expected).map
      (fun item => item.term.inferredMember)) =
    (((LexicalRussell.Direct.CutSource.unitalReading next).expose.coerce registry expected).map
      (fun item => item.term.inferredMember)) := by
  rw [Observation.coerceTo_exact,Observation.coerceTo_exact,SurfaceReading.normalized_expose_eq same]

/-- The same exact rebuilt lookup also has an actual canonical
native conversion, not just equal query results. -/
theorem SurfaceReading.normalized_expose_replay {first next : SurfaceReading scope}
    (same : first.inferredMember.unital = next.inferredMember.unital) :
    LexicalRussell.Direct.CutSource.NativeCutProof.PresentationReadingReplay
      (LexicalRussell.Direct.CutSource.unitalReading first).expose
      (LexicalRussell.Direct.CutSource.unitalReading next).expose :=
  LexicalRussell.Direct.CutSource.NativeCutProof.PresentationReadingReplay.of_inferred_eq
    (SurfaceReading.normalized_expose_eq same)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.PreparationCounterexample

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open PresheafNat (terminal)
open NamedReflection (separatingHost numeralRead)
open PathConfluenceObstruction (eqIso registry)

private abbrev site := Telescope.empty terminal
private abbrev ds := VariableDeclarations.default site
private abbrev raw := numeralRead site 7

private noncomputable def fixture : Host :=
  { separatingHost with lexical :=
    { separatingHost.lexical with
      conversions := registry
      typeName := fun scope _ => some (inferredExpected (numeralRead scope 7).inferredMember) } }

theorem registry_respects_unital : fixture.lexical.conversions.RespectsUnital := by
  intro _ _ _ _ _ _ _ _ _
  rfl

private abbrev body : CutSource site ds := .name 7
private abbrev written : Expr .formation 0 site.dimensionCount := .name 0
private abbrev command : CutSource site ds := .ascribeBuiltCode (.quote written) body
private abbrev goal : Lexical.TypeReading terminal := ⟨inferredExpected raw.inferredMember,none⟩
private abbrev code := Reading.fromFormation goal

private theorem atGoal : Forms fixture site ds written goal := .typeName rfl

private theorem identityOffers {c : Presheaf.{0}} {A : Small c} (first next : Derivation c A) :
    registry.query first next = some (FibrantIso.identity A) := by
  classical
  change (if same : A = A then some (eqIso same) else none) = _
  rw [dite_eq_left rfl]
  rfl

private def chosen : SurfaceAt site goal.expected.form :=
  ⟨_,.convert goal.expected.form (FibrantIso.identity _) raw.term,rfl⟩

private def legacy : SurfaceReading site := .ofDecorated (code.atDecodedFormation chosen).term

private theorem legacyChecks : Derives fixture command legacy := by
  have plain : Derives fixture body raw := .name rfl
  apply Derives.ascribeBuiltCode (.quote atGoal) plain
  exact (raw.coerce_exact _ _ chosen).mpr ⟨_,identityOffers _ _,rfl⟩

private noncomputable def used : SurfaceAt site goal.expected.form :=
  ⟨_,.convert goal.expected.form (FibrantIso.identity _) (unitalReading raw).term,rfl⟩

private noncomputable def prepared : SurfaceReading site := unitalReading (.ofDecorated used.term)

private theorem preparedChecks : eliminateUnital fixture (CodeExposurePrincipalOrigin.presented command) = some prepared := by
  have selected : (unitalReading raw).coerce fixture.lexical.conversions goal.expected.form = some used :=
    ((unitalReading raw).coerce_exact _ _ used).mpr ⟨_,identityOffers _ _,rfl⟩
  change eliminateWith fixture unitalReading (.ascribeBuilt written body) = _
  simp only [eliminateWith]
  change ((do
    let expected ← infer fixture site ds written
    let actual ← eliminateUnital fixture body
    let answer ← actual.coerce fixture.lexical.conversions expected.expected.form
    return SurfaceReading.ofDecorated answer.term) : Option _).map unitalReading = _
  rw [atGoal.accepts]
  have bodyRead : eliminateUnital fixture body = some (unitalReading raw) := rfl
  rw [bodyRead]
  simp only [Option.bind_eq_bind,Option.bind_some]
  rw [selected]
  rfl

private def nativeCodeHead {c : Presheaf.{0}} {A : Small c} : Derivation c A → Bool
  | .universeTerm _ => true
  | _ => false

/-- Both actual checks are admitted, but their complete unital
observations differ at the selected formation. Unit-stable conversion
queries alone therefore do not imply operand agreement. -/
theorem accepted_operand_counterexample :
    ∃ (host : Host) (site : Telescope terminal 0) (decls : VariableDeclarations site)
      (term : CutSource site decls) (before after : SurfaceReading site),
      host.lexical.conversions.RespectsUnital ∧ Derives host term before ∧
      eliminateUnital host (CodeExposurePrincipalOrigin.presented term) = some after ∧
      before.inferredMember.unital ≠ after.inferredMember.unital := by
  refine ⟨fixture,site,ds,command,legacy,prepared,registry_respects_unital,legacyChecks,preparedChecks,?_⟩
  intro same
  have head := congrArg (fun result : InferredMember terminal => nativeCodeHead result.formation) same
  change true = false at head
  cases head

theorem stableRegistry_not_preparationAgreement :
    ∃ host : Host, host.lexical.conversions.RespectsUnital ∧ ¬ PrincipalPreparationAgreement host := by
  obtain ⟨host,scope,vars,term,first,next,stable,old,new,different⟩ := accepted_operand_counterexample
  exact ⟨host,stable,fun claims => different (claims.operand old new)⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.PreparationCounterexample

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RawExposureCounterexample

open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open PresheafNat (terminal fibrantNat)
open NamedReflection (separatingHost)

private abbrev site := Telescope.empty terminal
private abbrev ds := VariableDeclarations.default site

private def natural (base : Presheaf.{0}) : Small base :=
  fibrantNat.reindex ⟨fun _ => (),fun _ _ => rfl⟩

private def direct {base : Presheaf.{0}} {n : Nat} (scope : Telescope base n) : SurfaceReading scope :=
  let domain := natural base
  let codomain := natural domain.family.total
  let body : Section codomain := ⟨⟨fun point => ⟨point,(7 : Nat)⟩,fun _ _ => rfl⟩,fun _ => rfl⟩
  .ofDecorated (.given (.pi (.given domain) (.given codomain)) (DependentPiSigma.lambda body))

private def stored {base : Presheaf.{0}} {n : Nat} (scope : Telescope base n) : SurfaceReading scope :=
  let read := direct scope
  .ofDecorated (.given (.pull read.formation (Map.identityMap base)) (read.member.pull (Map.identityMap base)))

private def host : Host :=
  { separatingHost with lexical := { separatingHost.lexical with termName := fun scope _ => some (stored scope) } }

private abbrev source : CutSource site ds := .name 0
private noncomputable abbrev normalized := unitalReading (stored site)

private theorem normalized_direct :
    normalized.inferredMember = (direct site).inferredMember := by
  apply (unitalReading_inferred _).trans
  exact (direct site).inferredMember.unital_pull_identity

private def pulledDomain {base : Presheaf.{0}} {n : Nat} {scope : Telescope base n}
    (reading : SurfaceReading scope) : Option Bool :=
  reading.productHead.map (fun head => head.head.rootIsPull)

private theorem prepared_domain_visible : pulledDomain normalized = some false := by
  have projected : (((normalized.productHead).map Observation.ProductHead.ofSurface).map (fun head => head.head.rootIsPull)) =
      some false := by
    rw [Observation.productHead_exact,normalized_direct]
    rfl
  simpa only [pulledDomain,Option.map_map,Function.comp_def,Observation.ProductHead.ofSurface] using projected

/-- The same admitted name uses a rebuilt product domain in the
original selector and a directly visible domain in the prepared
selector. Complete unital agreement cannot force the literal
selected domain to have the same pull constructor. -/
theorem accepted_product_literal_domain_mismatch :
    ∃ (host : Host) (s : Telescope terminal 0) (variables : VariableDeclarations s)
      (written : CutSource s variables) (before after : SurfaceReading s),
      Derives host written before ∧ eliminateUnital host (CodeExposurePrincipalOrigin.presented written) = some after ∧
        before.inferredMember.unital = after.inferredMember.unital ∧
        before.productHead.isSome = true ∧ after.productHead.isSome = true ∧
        before.productHead.map (fun head => head.head.rootIsPull) = some true ∧
        after.productHead.map (fun head => head.head.rootIsPull) = some false := by
  have same : (stored site).inferredMember.unital = normalized.inferredMember.unital :=
    ((congrArg InferredMember.unital (unitalReading_inferred (stored site))).trans
      (InferredMember.unital_idempotent (stored site).inferredMember)).symm
  have existsBefore : (stored site).productHead.isSome = true := rfl
  have keep := (SurfaceReading.normalized_head_availability same (WrittenPosition.ofScoped site .bottom)).1
  exact ⟨host,site,ds,source,stored site,normalized,.name rfl,rfl,same,existsBefore,
    keep.symm.trans existsBefore,rfl,prepared_domain_visible⟩

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource.RawExposureCounterexample
