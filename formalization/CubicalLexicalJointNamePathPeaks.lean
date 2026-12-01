import CubicalLexicalAnchoredIdentityRepair

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

open CutSource
open SimpleFunctions (ReductionJoin ReductionPath)

variable {parameters : Presheaf.{0}} {names : AnchoredNames parameters} {host : Host}
variable {catalogue : LostEndpointCatalogue} {profile : PrincipalSelectionProfile (names.install host)}
variable {context : Presheaf.{0}} {scope : Telescope context n} {decls : VariableDeclarations scope}

theorem name_jointTerminal (label : Nat) :
    ∀ target, ¬ ContextStep (names.jointRules host catalogue profile) (.name (decls := decls) label) target := by
  intro target step
  cases step with
  | root root =>
    rcases root with erased | selected | recovered
    · cases erased
    · rcases profile.selectedAscription_moves_iff.mp selected with principal | rest
      · cases profile.selected_principal principal
      · rcases rest with (erase | code) | expose
        · cases erase
        · cases code
        · cases expose
    · obtain ⟨offer, _, _⟩ := recovered
      cases offer.sourceEq

/-- At a named endpoint, the joint relation can only erase its
annotation by the ordinary exact identity query. -/
theorem ascribedName_jointStep {written : Expr .formation n scope.dimensionCount} {label : Nat}
    {target : CutSource scope decls}
    (step : ContextStep (names.jointRules host catalogue profile) (.ascribeBuilt written (.name label)) target) :
    target = .name label ∧
      IdentityAscriptionRoot (names.install host) (.ascribeBuilt written (.name (decls := decls) label)) (.name label) := by
  cases step with
  | root root =>
    rcases root with erased | selected | recovered
    · cases erased with
      | erase _ size _ => exact (Nat.not_lt_of_ge (by decide : (1 : Nat) ≤ 1) size).elim
    · rcases profile.selectedAscription_moves_iff.mp selected with principal | rest
      · cases profile.selected_principal principal
      · rcases rest with (erase | code) | expose
        · cases erase
          exact ⟨rfl, .erase ‹_› ‹_› ‹_›⟩
        · cases code
        · cases expose
    · obtain ⟨offer, _, _⟩ := recovered
      cases offer.sourceEq
  | ascribeBuilt _ inner => exact (name_jointTerminal label _ inner).elim

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames.JointPeakExample

open CutSource
open SimpleFunctions (ReductionJoin ReductionPath)
open PresheafNat (terminal fibrantNat)
open Russell.UATransport (intervalProduct intervalEndpoint)
open Sections (representable)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)
open DependentPaths (computedEndpoints endpointSite)
open Lexical (SubstitutionContext checkedEndpoints)
open PathConfluenceObstruction (registry eqIso convert_section_heq classicalBoundary)

private abbrev base := intervalProduct terminal
private abbrev scope := Telescope.empty terminal
private abbrev decls := VariableDeclarations.default scope
private def terminalMap (context : Presheaf.{0}) : Map context terminal := ⟨fun _ => (), fun _ _ => rfl⟩
private abbrev zeroSite := endpointSite terminal false

private theorem notPoint : terminal ≠ base := by
  intro equal
  have single : Subsingleton (base.At 0) := by
    rw [← equal]
    change Subsingleton PUnit
    infer_instance
  have endpoints : intervalEndpoint (e := 0) false = intervalEndpoint true :=
    congrArg Prod.snd (single.elim (((), intervalEndpoint false) : base.At 0) ((), intervalEndpoint true))
  let vertex : (representable 1).At 0 → Bool := Quot.lift
    (fun substitution => (substitution 0).erase.eval (fun _ => false))
    (fun _ _ agreement => agreement 0 _)
  exact Bool.noConfusion (congrArg vertex endpoints)

private noncomputable def projection {context : Presheaf.{0}} (_ : Telescope context n) : Map context base := by
  classical
  exact if same : context = base then same.symm ▸ Map.identityMap base else (terminalMap context).thenMap zeroSite

private theorem projectionAtLine : projection scope.dimension = Map.identityMap base := by
  classical
  simp [projection]

private theorem projectionAtPoint : projection scope = zeroSite := by
  classical
  unfold projection
  rw [dite_eq_right notPoint]
  exact Map.equal_of_apply_eq fun _ => rfl

private abbrev nat := fibrantNat.reindex (terminalMap base)
private def constant : Section nat := ⟨⟨fun site => ⟨site, (7 : Nat)⟩, fun _ _ => rfl⟩, fun _ => rfl⟩
private abbrev rootType : ExpectedType base := ⟨nat, .given nat⟩
private abbrev lineType : ExpectedType base := ⟨_, .pull rootType.form (Map.identityMap base)⟩
private abbrev lineValue : Section lineType.type := constant.pull (Map.identityMap base)
private abbrev endType (side : Bool) : ExpectedType terminal := ⟨_, .pull lineType.form (endpointSite terminal side)⟩
private abbrev lowerValue : Section (endType false).type := computedEndpoints lineValue false
private abbrev alternativeType : ExpectedType terminal := ⟨_, .pull rootType.form zeroSite⟩

noncomputable def names : AnchoredNames base where
  project := projection
  types label := if label = 0 then some rootType else if label = 1 then some lineType else none
  terms label := if label = 8 then some ⟨_, lineValue, lineType.form⟩
    else if label = 9 then some ⟨_, constant, rootType.form⟩ else none
  codes _ := none

noncomputable def host : Host where
  lexical := {
    conversions := registry
    typeName _ _ := none
    termName _ _ := none
    pathHead _ := none
    pathBoundary type := some (classicalBoundary type)
    glueBoundary _ := none
    kanBoundary _ _ := none
  }
  name _ _ := none
  meaning _ _ _ := none
  extension {_} {_} _ {_} {_} _ _ := none

noncomputable abbrev installed := names.install host
theorem carrierQueries : CarrierConversions host.lexical.conversions := fun _ _ _ => rfl

private abbrev position : BoundSides.Dimension scope.dimensionCount := .bottom
private abbrev dimCut := SubstitutionContext.singleDimension decls position
private abbrev familyCode : Expr .formation 0 (scope.dimensionCount + 1) := .name 0
private abbrev endCode : Expr .formation 0 scope.dimensionCount := .name 1
abbrev bare : CutSource scope decls := .cut dimCut (.name 9)
abbrev written : CutSource scope decls := .ascribeBuilt endCode bare
abbrev leftTarget : CutSource scope decls := .ascribeBuilt endCode (.name 9)
abbrev rightTarget : CutSource scope decls := .name 8

private def lowRead : SurfaceReading scope := .ofDecorated (.given (endType false).form lowerValue)
private def bodyRead : SurfaceReading scope.dimension := .ofDecorated (.given lineType.form lineValue)
private def otherRead : SurfaceReading scope := .ofDecorated (.given alternativeType.form (constant.pull zeroSite))

private theorem formedLine : Forms installed scope.dimension decls.dimensionExtension familyCode ⟨lineType, none⟩ := by
  apply Forms.typeName
  change some (⟨_, .pull rootType.form (projection scope.dimension)⟩ : ExpectedType base) = some lineType
  exact congrArg (fun move : Map base base => some (⟨_, .pull rootType.form move⟩ : ExpectedType base)) projectionAtLine

private theorem formedEnd : Forms installed scope decls endCode ⟨endType false, none⟩ := by
  apply Forms.typeName
  change some (⟨_, .pull lineType.form (projection scope)⟩ : ExpectedType terminal) = some (endType false)
  exact congrArg (fun move : Map terminal base => some (⟨_, .pull lineType.form move⟩ : ExpectedType terminal)) projectionAtPoint

private theorem lowAt : Derives installed (.name (decls := decls) 8) lowRead := by
  apply Derives.name
  change some (.ofDecorated (.given (.pull lineType.form (projection scope)) (lineValue.pull (projection scope)))) = some lowRead
  exact congrArg (fun move : Map terminal base => some
    (SurfaceReading.ofDecorated (scope := scope) (.given (.pull lineType.form move) (lineValue.pull move)))) projectionAtPoint

private theorem bodyAt : Derives installed (.name (decls := decls.dimensionExtension) 9) bodyRead := by
  apply Derives.name
  change some (.ofDecorated (.given (.pull rootType.form (projection scope.dimension))
    (constant.pull (projection scope.dimension)))) = some bodyRead
  exact congrArg (fun move : Map base base => some
    (SurfaceReading.ofDecorated (scope := scope.dimension) (.given (.pull rootType.form move) (constant.pull move)))) projectionAtLine

private theorem otherAt : Derives installed (.name (decls := decls) 9) otherRead := by
  apply Derives.name
  change some (.ofDecorated (.given (.pull rootType.form (projection scope)) (constant.pull (projection scope)))) = some otherRead
  exact congrArg (fun move : Map terminal base => some
    (SurfaceReading.ofDecorated (scope := scope) (.given (.pull rootType.form move) (constant.pull move)))) projectionAtPoint

private theorem offers {context : Presheaf.{0}} {first next : Small context}
    (original : Derivation context first) (goal : Derivation context next) (same : first = next) :
    installed.lexical.conversions.query original goal = some (eqIso same) := by
  classical
  change (if equal : first = next then some (eqIso equal) else none) = _
  exact dite_eq_left same

private theorem upperCarrier : (endType false).type = (endType true).type := by
  change ((fibrantNat.reindex (terminalMap base)).reindex (Map.identityMap base)).reindex zeroSite =
    ((fibrantNat.reindex (terminalMap base)).reindex (Map.identityMap base)).reindex (endpointSite terminal true)
  rw [nat.reindex_identity, fibrantNat.reindex_compose, fibrantNat.reindex_compose]
  exact congrArg fibrantNat.reindex (Map.equal_of_apply_eq fun _ => rfl)

private def lowSelected : SurfaceAt scope (endType false).form :=
  ⟨_, .convert (endType false).form (FibrantIso.identity _) lowRead.term, rfl⟩

private def highSelected : SurfaceAt scope (endType true).form :=
  ⟨_, .convert (endType true).form (eqIso upperCarrier) lowRead.term, rfl⟩

private def lineSelected : SurfaceAt scope.dimension lineType.form :=
  ⟨_, .convert lineType.form (FibrantIso.identity _) bodyRead.term, rfl⟩

private noncomputable def boundary : CutBoundary.PathPremises installed.lexical lineType.form lowRead lowRead bodyRead := by
  refine ⟨lowSelected, highSelected, lineSelected, ?_, ?_, ?_, classicalBoundary lineType.type, rfl, ?_⟩
  · exact (lowRead.coerce_exact _ _ _).mpr ⟨_, offers _ _ rfl, rfl⟩
  · exact (lowRead.coerce_exact _ _ _).mpr ⟨_, offers _ _ upperCarrier, rfl⟩
  · exact (bodyRead.coerce_exact _ _ _).mpr ⟨_, offers _ _ rfl, rfl⟩
  · have same : lineSelected.member = lineValue := section_eq_of_member (Map.equal_of_apply_eq fun _ => rfl)
    intro side
    rw [same]
    apply Map.equal_of_apply_eq
    intro d site
    cases side with
    | false => rfl
    | true =>
      have conversion := convert_section_heq upperCarrier lowerValue site
      exact eq_of_heq ((show HEq ((computedEndpoints lineValue true).member.apply site)
        (lowerValue.member.apply site) from HEq.rfl).trans conversion.symm)

private theorem atZero : Geometry.AtEndpoint (WrittenPosition.ofScoped scope position) false := by
  apply (Geometry.atEndpoint_iff _ _).mpr
  rw [WrittenPosition.interpret_scoped]
  exact Map.equal_of_apply_eq fun _ => rfl

private theorem cutAtZero : dimCut.geometry.map = zeroSite :=
  Map.equal_of_apply_eq fun _ => rfl

private theorem over : names.OverParameters dimCut := by
  change dimCut.geometry.map.thenMap (projection scope.dimension) = projection scope
  calc
    _ = zeroSite.thenMap (projection scope.dimension) :=
      congrArg (fun move : Map terminal base => move.thenMap (projection scope.dimension)) cutAtZero
    _ = zeroSite.thenMap (Map.identityMap base) :=
      congrArg (fun move : Map base base => zeroSite.thenMap move) projectionAtLine
    _ = zeroSite := Map.equal_of_apply_eq fun _ => rfl
    _ = projection scope := projectionAtPoint.symm

private theorem bareAt : Derives installed bare lowRead := by
  have same := congrArg (fun map : Map terminal base => bodyRead.pull scope map) cutAtZero
  change bodyRead.pull scope dimCut.geometry.map = lowRead at same
  exact same ▸ Derives.cut bodyAt

private theorem sourceAt : Derives installed written (.ofDecorated lowSelected.term) :=
  .ascribeBuilt formedEnd bareAt boundary.lowChecked

private def rawLine : SurfaceAt scope.dimension lineType.form :=
  ⟨lineValue, .given lineType.form lineValue, rfl⟩

private def rawEnd : SurfaceAt scope (endType false).form :=
  ⟨lowerValue, .given (endType false).form lowerValue, rfl⟩

private theorem lineIdentity :
    IdentityAscriptionRoot installed (.ascribeBuilt familyCode (.name (decls := decls.dimensionExtension) 9)) (.name 9) :=
  .erase (checked := rawLine) formedLine bodyAt (offers _ _ rfl)

private theorem endIdentity :
    IdentityAscriptionRoot installed (.ascribeBuilt endCode (.name (decls := decls) 8)) (.name 8) :=
  .erase (checked := rawEnd) formedEnd lowAt (offers _ _ rfl)

noncomputable def profile : PrincipalSelectionProfile installed := by
  classical
  exact ⟨⟨⟨fun _ _ => inferInstance, fun _ _ _ => inferInstance⟩,
      fun {c} {_} _ => if same : c = terminal then some (same.symm ▸ FiniteGenerators.terminal) else none,
      fun _ _ _ _ => []⟩, fun _ => []⟩

private theorem generatorsAt : profile.kan.generators scope = some FiniteGenerators.terminal := by
  classical
  simp [profile]

private noncomputable def actualPath : CheckedDeclaredPath installed familyCode (.name 8) (.name 8)
    (.name (decls := decls.dimensionExtension) 9) :=
  ⟨⟨lineType, none⟩, _, _, _, formedLine, lowAt, lowAt, bodyAt, boundary⟩

private def proposal : LostEndpointProposal bare :=
  ⟨position, .name 9, rfl, familyCode, 8, 8, false, endCode⟩

private theorem proposalEligible : proposal.Eligible profile := by
  refine ⟨⟨_, generatorsAt⟩, atZero, ?_, ⟨actualPath, formedEnd⟩, lineIdentity⟩
  intro _ _ impossible
  cases impossible

noncomputable def catalogue : LostEndpointCatalogue := by
  intro c n s ds input
  classical
  by_cases hc : c = terminal
  · subst c
    by_cases hn : n = 0
    · subst n
      by_cases hs : s = scope
      · subst s
        by_cases hd : ds = decls
        · subst ds
          by_cases same : input = bare
          · subst input
            exact [proposal]
          · exact []
        · exact []
      · exact []
    · exact []
  · exact []

private theorem catalogueHere : catalogue bare = [proposal] := by
  classical
  simp [catalogue]

private theorem chosenEndpointNormal :
    (profile.normalizeSelectedAscription (.ascribeBuilt endCode (.name (decls := decls) 8))).normal = rightTarget := by
  apply profile.normalizeSelectedAscription_unique
  · exact .single (.root (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl endIdentity)))))
  · intro target earlier
    exact (name_jointTerminal (names := names) (host := host) (catalogue := catalogue)
      (profile := profile) 8 target) (earlier.weakenRoots (nextRule := names.jointRules host catalogue profile)
          (fun move => .inr (.inl move)))

private theorem proposal_returns_name
    {result : {target : CutSource scope decls // LostNamedEndpointRoot profile bare target}}
    (tested : proposal.check profile = some result) : result.val = rightTarget := by
  simp only [LostEndpointProposal.check, generatorsAt] at tested
  split at tested
  · split at tested
    · split at tested
      · cases tested
      · split at tested
        · have named := (congrArg Subtype.val (Option.some.inj tested)).symm
          exact named.trans chosenEndpointNormal
        · cases tested
    · cases tested
  · cases tested

noncomputable abbrev rules := names.jointRules host catalogue profile

theorem sourceAnchoredErasure : names.EraseRoot host written leftTarget :=
  .erase (.cut over .name) (by decide : 1 < bare.reductionWeight) sourceAt

theorem sourceIdentityErasure : IdentityAscriptionRoot installed written bare :=
  .erase (checked := rawEnd) formedEnd bareAt (offers _ _ rfl)

private theorem source_left : ContextStep rules written leftTarget := .root (.inl sourceAnchoredErasure)

theorem selectedRecoveredRoot : (catalogue.recoveredRules profile).moves bare rightTarget := by
  obtain ⟨result, tested⟩ := Option.isSome_iff_exists.mp (proposal.check_present profile proposalEligible)
  exact ⟨proposal, by simp [catalogueHere], result, tested, proposal_returns_name tested⟩

theorem sourceEndpointRecovery : ContextStep rules written (.ascribeBuilt endCode rightTarget) :=
  .ascribeBuilt _ (.root (.inr (.inr selectedRecoveredRoot)))

private theorem source_right : ContextSteps rules written rightTarget :=
  .more sourceEndpointRecovery (.single (.root (.inr (.inl
    (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl endIdentity))))))))

private def pullDepth : {c : Presheaf.{0}} → {type : Small c} → Derivation c type → Nat
  | _, _, .pull previous _ => pullDepth previous + 1
  | _, _, _ => 0

private theorem left_no_identity :
    ¬ IdentityAscriptionRoot installed leftTarget (.name 9) := by
  intro erase
  cases erase with
  | erase found named offered =>
    rename_i goal _ checked
    have same := congrArg Lexical.TypeReading.expected
      (Option.some.inj (found.accepts.symm.trans formedEnd.accepts))
    cases same
    have read := congrArg SurfaceReading.inferredMember (sameReading named otherAt)
    rw [SurfaceReading.ofDecorated_inferredMember, SurfaceAt.literalReading] at read
    have contrary := congrArg (fun got : InferredMember terminal => pullDepth got.formation) read
    change (2 : Nat) = 1 at contrary
    cases contrary

private theorem left_terminal : ∀ target, ¬ ContextStep rules leftTarget target :=
  fun _ step => left_no_identity (ascribedName_jointStep step).2

private theorem right_terminal : ∀ target, ¬ ContextStep rules rightTarget target :=
  name_jointTerminal 8

private theorem endpoint_descendant {target : CutSource scope decls}
    (path : ContextSteps rules (.ascribeBuilt endCode rightTarget) target) :
    target = .ascribeBuilt endCode rightTarget ∨ target = rightTarget := by
  cases path with
  | refl => exact .inl rfl
  | more step moves =>
    have moved := (ascribedName_jointStep step).1
    change _ = rightTarget at moved
    exact .inr (ReductionPath.eq_of_normal right_terminal (moved ▸ moves)).symm

/-- The failure already occurs at a single anchored root and a single
proper recovered endpoint step under its type ascription. -/
theorem actual_anchored_erasure_lost_endpoint_local_peak :
    ContextStep rules written leftTarget ∧
    ContextStep rules written (.ascribeBuilt endCode rightTarget) ∧
    ¬ ReductionJoin (ContextStep rules) leftTarget (.ascribeBuilt endCode rightTarget) := by
  refine ⟨source_left, sourceEndpointRecovery, ?_⟩
  rintro ⟨target, lhs, rhs⟩
  have fixed := ReductionPath.eq_of_normal left_terminal lhs
  rcases endpoint_descendant rhs with same | same
  · have different := fixed.trans same
    cases different
  · have different := fixed.trans same
    cases different

/-- Removing an anchored name spine and recovering a checked Path
endpoint can lead to distinct terminal terms in the joint relation.
Both accepted results still have the same exact checker observation. -/
theorem actual_anchored_erasure_lost_endpoint_nonconfluent :
    ContextStep rules written leftTarget ∧ ContextSteps rules written rightTarget ∧
    (∃ reading, Derives installed written reading) ∧
    observe installed leftTarget = observe installed rightTarget ∧
    ¬ ReductionJoin (ContextStep rules) leftTarget rightTarget := by
  have sound : RootSound rules installed := names.jointSound host catalogue profile carrierQueries
  refine ⟨source_left, source_right, ⟨_, sourceAt⟩,
    (source_left.toEquality sound).observe_eq.symm.trans (source_right.toEquality sound).observe_eq, ?_⟩
  rintro ⟨target, lhs, rhs⟩
  have different := (ReductionPath.eq_of_normal left_terminal lhs).trans
    (ReductionPath.eq_of_normal right_terminal rhs).symm
  cases different

private theorem end_annotation_unique {candidate : Expr .formation 0 scope.dimensionCount}
    {reading : Lexical.TypeReading terminal} (formed : Forms installed scope decls candidate reading)
    (depth : pullDepth reading.expected.form = 2) : candidate = endCode := by
  cases formed with
  | typeName offered =>
    rename_i label selected
    by_cases zero : label = 0
    · subst label
      have shape : (⟨_, .pull rootType.form (names.project scope)⟩ : ExpectedType terminal) = selected :=
        Option.some.inj offered
      change pullDepth selected.form = 2 at depth
      rw [← shape] at depth
      change 1 = 2 at depth
      cases depth
    · by_cases one : label = 1
      · subst label
        rfl
      · simp [AnchoredNames.install, names, zero, one] at offered
  | pi => cases depth
  | sigma => cases depth
  | path => cases depth
  | decode => cases depth
  | glue => cases depth

/-- The real fork supplies the missing endpoint certificate and its
annotation is already the unique written spelling of that goal. -/
theorem actual_canonical_endpoint_merge : CanonicalEndpointMerge installed leftTarget rightTarget := by
  classical
  let actual := checkedDeclaredPathFork formedLine lowAt lowAt bodyAt boundary position false atZero formedEnd
  let beta := CutSource.cut dimCut (.ascribeBuilt familyCode (.name 9))
  let goal := endType false
  let right : EndpointSpelling installed beta goal := ⟨endCode, ⟨8, beta, actual, .refl _⟩, ⟨none, formedEnd⟩⟩
  obtain ⟨checked⟩ := actual.exact
  obtain ⟨moved, targetAt, exactRead⟩ :=
    (names.eraseRules_sound carrierQueries sourceAnchoredErasure).transport sourceAt
  have output := (congrArg SurfaceReading.inferredMember
    (sameReading checked.targetAt (.ascribeBuilt formedEnd lowAt boundary.lowChecked))).trans exactRead
  obtain ⟨fork⟩ := actual.transfer_endpoint formedEnd checked.targetAt targetAt output
  let left : EndpointSpelling installed beta goal := ⟨endCode, ⟨9, beta, fork, .refl _⟩, ⟨none, formedEnd⟩⟩
  let least : LeastWrittenAnnotation installed decls goal := ⟨⟨endCode, left.annotation⟩, fun other => by
    have unique := end_annotation_unique other.2.accepts rfl
    simpa only [unique] using Nat.le_refl (writtenFormationRank endCode)⟩
  exact .bare left right least endIdentity

theorem actual_anchored_erasure_repaired_by_canonical_endpoint :
    ContextSteps profile.withCanonicalEndpointMerges leftTarget rightTarget :=
  .single (.root (.inr actual_canonical_endpoint_merge))

theorem actual_merge_conversion : SourceConversion rules leftTarget rightTarget :=
  .more (.inr source_left) (source_right.lift id (fun step => .single (.inl step)))

private def typeDeclarations : TypeNameSupport names where
  labels := [0, 1]
  covers label present := by
    by_cases zero : label = 0
    · simp [zero]
    · by_cases one : label = 1
      · simp [one]
      · simp [names, zero, one] at present

/-- The original ascription and the anchored result are recovered
from the two actual declarations in the example's table. -/
theorem actual_identity_peer_joins (tests : names.ParameterTests) :
    ReductionJoin (ContextStep (names.repairedRules host catalogue profile typeDeclarations.identityOffers tests))
      leftTarget bare :=
  typeDeclarations.joins_selected catalogue tests sourceAnchoredErasure
    (.root (profile.selectedAscription_moves_iff.mpr (.inr (.inl (.inl sourceIdentityErasure)))))

theorem actual_recovered_peer_joins (tests : AscriptionGoalTests installed) :
    ReductionJoin (ContextStep profile.withCanonicalEndpointMerges)
      leftTarget (.ascribeBuilt endCode rightTarget) :=
  names.anchored_lost_join host profile carrierQueries sourceAnchoredErasure sourceIdentityErasure
    (catalogue.recovered_sound profile selectedRecoveredRoot) tests

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.AnchoredNames.JointPeakExample
