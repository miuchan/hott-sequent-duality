import CubicalLexicalDirectSelectedAscriptionConfluence
import CubicalLexicalDirectCanonicalAscriptionAliases
import CubicalLexicalDirectSelectedEndpointRecovery
import CubicalLexicalDirectOpaqueKanPeak

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open CutBoundary (FullWall fullWallTarget upperWallCut)
open SimpleFunctions (ReductionJoin ReductionPath)

variable {context : Presheaf.{0}} {count : Nat} {scope : Telescope context count}
variable {decls : VariableDeclarations scope} {host : Host}

/-- The selected principal rules with both kinds of identity
ascription, code exposure, declared endpoints, checked endpoint
repair and least-spelling type aliases. -/
def PrincipalSelectionProfile.selectedEndpointTypeRules (profile : PrincipalSelectionProfile host) : RootRelation :=
  withCanonicalTypeAliases host (withDeclaredEndpoints host
    ⟨fun first next => profile.selectedAscriptionRules.moves first next ∨
       (endpointRepairAfterAscriptionRules host).moves first next⟩)

def PrincipalSelectionProfile.selectedEndpointNameRules (profile : PrincipalSelectionProfile host) : RootRelation :=
  ⟨fun first next => profile.selectedEndpointTypeRules.moves first next ∨
    (checkedNameAliasRules host).moves first next⟩

theorem PrincipalSelectionProfile.selectedEndpointName_sound (profile : PrincipalSelectionProfile host) :
    RootSound profile.selectedEndpointNameRules host := by
  intro _ _ _ _ _ _ edge
  rcases edge with earlier | name
  · rcases earlier with ((prior | repair) | endpoint) | alias
    · exact profile.selectedAscription_sound prior
    · exact endpointRepairAfterAscription_sound host repair
    · exact declaredEndpointRules_sound host endpoint
    · exact canonicalTypeAlias_sound host alias
  · exact checkedNameAliasRules_sound host name

private def opaqueLabel : {c : Presheaf.{0}} → {n : Nat} → {s : Telescope c n} →
    {ds : VariableDeclarations s} → CutSource s ds → Option Nat
  | _, _, _, _, .name label => some label
  | _, _, _, _, .ascribeBuilt _ child | _, _, _, _, .cut _ child => opaqueLabel child
  | _, _, _, _, _ => none

private theorem opaqueLabel_script {first next : CutSource scope decls} (same : ScriptEquivalent first next) :
    opaqueLabel first = opaqueLabel next := by
  induction same with
  | symm _ exactRead => exact exactRead.symm
  | trans _ _ one two => exact one.trans two
  | ascribeBuilt _ _ ih | cut _ _ _ _ _ ih => exact ih
  | _ => rfl

private def opaqueLabelClass : ScriptClass scope decls → Option Nat :=
  Quotient.lift opaqueLabel (fun _ _ same => opaqueLabel_script same)

/-- Hosts with no declared Path boundary tester cannot create
the checked redex needed by any endpoint repair. -/
abbrev DeclinesPathBoundary (host : Host) : Prop :=
  ∀ {c : Presheaf.{0}} (ambient : DependentPaths.Ambient c), host.lexical.pathBoundary ambient = none

private theorem noEndpointFork (declines : DeclinesPathBoundary host) {beta endpoint : CutSource scope decls}
    (fork : CheckedEndpointFork host beta endpoint) : False := by
  rcases fork with ⟨_, _, _, _, _, beta, _, _, _⟩
  cases beta with
  | declaredPath _ _ _ _ boundary _ | endpoint _ _ _ _ boundary _ _ _ _ =>
    have offered := boundary.offered
    rw [declines] at offered
    cases offered

private theorem noEndpointRepair (declines : DeclinesPathBoundary host) {first next : CutSource scope decls}
    (root : (endpointRepairAfterAscriptionRules host).moves first next) : False := by
  obtain ⟨_, _, initial, _, _⟩ := root
  obtain ⟨_, repair, _⟩ := initial
  cases repair with
  | toEndpoint fork _ | toBeta fork _ => exact noEndpointFork declines fork

private theorem principal_opaque_head {first next : CutSource scope decls} (root : PrincipalRoot host first next) :
    opaqueLabel first = none := by
  cases root <;> rfl

private theorem selectedEndpointType_opaque_root (profile : PrincipalSelectionProfile host)
    (declines : DeclinesPathBoundary host) {first next : CutSource scope decls} {label : Nat}
    (root : profile.selectedEndpointTypeRules.moves first next) (labelled : opaqueLabel first = some label) :
    opaqueLabel next = some label := by
  rcases root with ((prior | repair) | endpoint) | alias
  · rcases profile.selectedAscription_moves_iff.mp prior with selected | ascription
    · rw [principal_opaque_head (profile.selected_principal selected)] at labelled
      cases labelled
    · rcases ascription with (type | code) | exposed
      · cases type
        exact labelled
      · cases code
        cases labelled
      · cases exposed
        cases labelled
  · exact (noEndpointRepair declines repair).elim
  · rw [principal_opaque_head (declaredEndpointRules_principal endpoint)] at labelled
    cases labelled
  · cases alias
    exact labelled

private theorem selectedEndpointType_opaque_step (profile : PrincipalSelectionProfile host)
    (declines : DeclinesPathBoundary host) {first next : CutSource scope decls} {label : Nat}
    (step : ContextStep profile.selectedEndpointTypeRules first next) (labelled : opaqueLabel first = some label) :
    opaqueLabel next = some label := by
  induction step with
  | root move => exact selectedEndpointType_opaque_root profile declines move labelled
  | ascribeBuilt _ _ same | cut _ _ same => exact same labelled
  | _ => cases labelled

private theorem selectedEndpointType_opaque_path (profile : PrincipalSelectionProfile host)
    (declines : DeclinesPathBoundary host) {first next : ScriptClass scope decls} {label : Nat}
    (path : ReductionPath (QuotientScriptStep profile.selectedEndpointTypeRules) first next)
    (labelled : opaqueLabelClass first = some label) : opaqueLabelClass next = some label := by
  induction path with
  | refl => exact labelled
  | more step _ continuing =>
    apply continuing
    obtain ⟨_, _, actual, rfl, rfl⟩ := step
    exact selectedEndpointType_opaque_step profile declines actual labelled

/-- The type-level operations and code exposure cannot make two
distinct opaque leaves join, even after writing different scripts. -/
theorem selectedEndpointType_opaque_nonjoin (profile : PrincipalSelectionProfile host)
    (declines : DeclinesPathBoundary host) {first next : CutSource scope decls}
    {left right : Nat} (different : left ≠ right)
    (firstLabel : opaqueLabel first = some left) (nextLabel : opaqueLabel next = some right) :
    ¬ ReductionJoin (QuotientScriptStep profile.selectedEndpointTypeRules) (scriptClass first) (scriptClass next) := by
  rintro ⟨_, fromFirst, fromNext⟩
  have same := (selectedEndpointType_opaque_path profile declines fromFirst firstLabel).symm.trans
    (selectedEndpointType_opaque_path profile declines fromNext nextLabel)
  exact different (Option.some.inj same)

/-- A checked primitive term alias follows the actual whole wall
through its two written annotations and the upper mixed cut. -/
theorem fullWall_named_alias_step (profile : PrincipalSelectionProfile host)
    (guard : WrittenFace scope) (full : FullWall guard)
    (wallType : Expr .formation count (scope.dimensionCount + 1))
    (upperType : Expr .formation count scope.dimensionCount)
    {before after : Nat} (smaller : after < before)
    {sourceRead targetRead : SurfaceReading (.dimension (.face scope guard.interpret.face))}
    (sourceAt : Derives host (.name (decls := (decls.faceExtension guard.interpret.face).dimensionExtension) before)
      sourceRead)
    (targetAt : Derives host (.name (decls := (decls.faceExtension guard.interpret.face).dimensionExtension) after)
      targetRead)
    (same : sourceRead.inferredMember = targetRead.inferredMember) :
    ContextStep profile.selectedEndpointNameRules
      (fullWallTarget (decls := decls) guard full (.name before) wallType upperType)
      (fullWallTarget (decls := decls) guard full (.name after) wallType upperType) :=
  .ascribeBuilt upperType (.cut (upperWallCut decls guard full) (.ascribeBuilt wallType
    (.root (rule := profile.selectedEndpointNameRules) (.inr (.alias smaller sourceAt targetAt same)))))

private def wallElaboration {arity : Nat} {family : Expr .formation count (scope.dimensionCount + 1)}
    {cap : CutSource scope decls} {guards : Fin arity → WrittenFace scope}
    {walls : ∀ i, WallSource (decls := decls) guards i}
    (_ : CheckedKanHead host family cap guards walls) (row : Fin arity) :
    Option (SurfaceReading (.dimension (.face scope (guards row).interpret.face))) :=
  eliminate host (walls row)

/-- The original checked opaque two-wall example survives the
selected, endpoint and type-alias extension as a nonjoin of its
two residuals. The primitive-name rule repairs it in one step. -/
theorem opaqueKan_residual_alias_boundary :
    ∃ (host : Host) (ds : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : CutSource (Telescope.empty PresheafNat.terminal) ds),
      (∃ read, Derives host source read) ∧ PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      observe host first = observe host next ∧
      ∀ profile : PrincipalSelectionProfile host,
        (¬ ReductionJoin (QuotientScriptStep profile.selectedEndpointTypeRules) (scriptClass first) (scriptClass next)) ∧
          ContextStep profile.selectedEndpointNameRules next first := by
  obtain ⟨⟨read, accepted⟩, left, right, exactRead, _⟩ := OpaqueKanExample.accepted_opaque_wall_peak
  refine ⟨_, _, _, _, _, ⟨read, eliminate_reflects _ _ _ accepted⟩, left, right, exactRead, fun profile => ?_⟩
  refine ⟨selectedEndpointType_opaque_nonjoin profile (fun _ => rfl) (by decide : 8 ≠ 9) rfl rfl, ?_⟩
  obtain ⟨head, _, _, certificate, _⟩ := left.kanCertificate
  have sameOffers : wallElaboration head (1 : Fin 2) = wallElaboration head (0 : Fin 2) := rfl
  have atLeft := (head.wallsAt (0 : Fin 2)).accepts
  have atRight := (head.wallsAt (1 : Fin 2)).accepts
  have sameReadings : head.sides (1 : Fin 2) = head.sides (0 : Fin 2) :=
    Option.some.inj (atRight.symm.trans (sameOffers.trans atLeft))
  exact fullWall_named_alias_step profile _ certificate.full (.name 1) (.name 2) (by decide : 8 < 9)
    (head.wallsAt (1 : Fin 2)) (head.wallsAt (0 : Fin 2)) (congrArg SurfaceReading.inferredMember sameReadings)

private abbrev RespectsNameTag (host : Host) (classify : Nat → Bool) : Prop :=
  ∀ {c : Presheaf.{0}} {n} {s : Telescope c n} {ds : VariableDeclarations s} {i j : Nat},
    CheckedNameAliasRoot host (.name (decls := ds) i) (.name j) → classify i = classify j

private theorem nameAlias_opaque_tag {classify : Nat → Bool} (respects : RespectsNameTag host classify)
    {first next : CutSource scope decls} {tag : Bool}
    (move : ContextStep (checkedNameAliasRules host) first next)
    (classified : (opaqueLabel first).map classify = some tag) : (opaqueLabel next).map classify = some tag := by
  induction move with
  | root alias =>
    cases alias with
    | alias smaller firstAt nextAt same =>
      change some (classify _) = some tag at classified
      change some (classify _) = some tag
      rw [← respects (CheckedNameAliasRoot.alias smaller firstAt nextAt same)]
      exact classified
  | ascribeBuilt _ _ inside | cut _ _ inside => exact inside classified
  | _ => cases classified

private theorem selectedEndpointName_opaque_tag {classify : Nat → Bool}
    (profile : PrincipalSelectionProfile host) (declines : DeclinesPathBoundary host)
    (respects : RespectsNameTag host classify)
    {first next : ScriptClass scope decls} {tag : Bool}
    (path : ReductionPath (QuotientScriptStep profile.selectedEndpointNameRules) first next)
    (classified : (opaqueLabelClass first).map classify = some tag) :
    (opaqueLabelClass next).map classify = some tag := by
  induction path with
  | refl => exact classified
  | more step _ continuing =>
    apply continuing
    obtain ⟨_, _, actual, rfl, rfl⟩ := step
    rcases ContextStep.splitRootUnion (left := profile.selectedEndpointTypeRules) (right := checkedNameAliasRules host)
        actual with prior | rename
    · obtain ⟨label, found, exactTag⟩ := Option.map_eq_some_iff.mp classified
      exact Option.map_eq_some_iff.mpr
        ⟨label, selectedEndpointType_opaque_step profile declines prior found, exactTag⟩
    · exact nameAlias_opaque_tag respects rename classified

/-- Exact agreement of the checked walls does not force their raw
formations to agree. Even all the named and type-level repairs leave
the two residuals separated in this inhabited example. -/
theorem heterogeneous_wall_residuals_do_not_join :
    ∃ (host : Host) (ds : VariableDeclarations (Telescope.empty PresheafNat.terminal))
      (source first next : CutSource (Telescope.empty PresheafNat.terminal) ds),
      (∃ read, Derives host source read) ∧ PrincipalRoot host source first ∧ PrincipalRoot host source next ∧
      observe host first = observe host next ∧
      ∀ profile : PrincipalSelectionProfile host,
        ¬ ReductionJoin (QuotientScriptStep profile.selectedEndpointNameRules) (scriptClass first) (scriptClass next) := by
  obtain ⟨host, first, next, observes, declines, respects⟩ := OpaqueKanExample.heterogeneous_wall_peak
  obtain ⟨accepted⟩ := first.exact
  refine ⟨host, _, _, _, _, ⟨_, accepted.sourceAt⟩, first, next, observes, fun profile ⟨_, firstPath, nextPath⟩ => ?_⟩
  have fromFirst := selectedEndpointName_opaque_tag (classify := fun label => decide (label = 9))
    profile declines respects firstPath (tag := false) rfl
  have fromNext := selectedEndpointName_opaque_tag (classify := fun label => decide (label = 9))
    profile declines respects nextPath (tag := true) rfl
  exact Bool.false_ne_true (Option.some.inj (fromFirst.symm.trans fromNext))

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
