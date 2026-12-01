import CubicalNativeLiteralCutFusion
import CubicalUnitalConversionReplay
import CubicalRussellIsoPathSquare

namespace NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource

open NativeCutProof (CompiledReadingConversion ExactNativeComputations nativeFusionRoots
  nativeFusionRoots_preservesFormation NativeWithCutFusion SymmetricConversion)
open FormationCompiler (Derivation)
open ScheduledRussellProducts (Small)

private theorem iso_eq_cast_identity {context : Presheaf.{0}} {first next : Small context}
    (same : first = next) (iso : FibrantIso first next)
    (acts : ∀ {d} (member : first.family.total.At d), HEq (iso.forward.value.apply member) member) :
    iso = FibrantIso.relabel rfl same (FibrantIso.identity first) := by
  cases same
  apply FibrantIso.eq_of_forward
  exact FamilyMap.equal_of_value_eq (fun member => eq_of_heq (acts member))

theorem flattenPullback_identityIso_eq_relabel {old middle new : Presheaf.{0}} (type : Small old)
    (outer : Map middle old) (inner : Map new middle) :
    (LexicalRussell.Direct.flattenPullback type outer inner).identityIso =
      FibrantIso.relabel rfl (type.reindex_compose outer inner) (FibrantIso.identity ((type.reindex outer).reindex inner)) := by
  let flatten := LexicalRussell.Direct.flattenPullback type outer inner
  apply iso_eq_cast_identity
  intro d member
  have parameter := flatten.map.over member
  have projection := congrArg (fun (map : Map _ _) => map.apply (d := d) member)
    (LexicalRussell.Direct.flattenPullback_projects type outer inner)
  change (⟨outer.apply (inner.apply (flatten.map.value.apply member).1), (flatten.map.value.apply member).2⟩ :
    type.family.total.At d) = ⟨outer.apply (inner.apply member.1), member.2⟩ at projection
  change (flatten.map.value.apply member).1 = member.1 at parameter
  exact heq_of_eq (Sigma.ext parameter (Sigma.mk.inj projection).2)

private theorem reverseThen_relabel {context : Presheaf.{0}} {first next target : Small context}
    (same : first = next) (iso : FibrantIso first target) :
    let flatten := FibrantIso.relabel rfl same (FibrantIso.identity first)
    let reverse : FibrantIso next first := ⟨flatten.backward, flatten.forward, flatten.forward_backward,
      flatten.backward_forward, flatten.backward_preserves, flatten.forward_preserves⟩
    reverse.thenIso iso = FibrantIso.relabel same rfl iso := by
  cases same
  apply FibrantIso.eq_of_forward
  exact FamilyMap.equal_of_value_eq (fun _ => rfl)

/-- The Cartesian transport premise of the literal fusion rule is
the exact conversion obtained by transporting the source type along
split reindexing composition. Both selected maps agree, not just
their value on the operand being checked. -/
theorem fusedCutConversion_eq_relabel {old middle new : Presheaf.{0}} {type : Small old} {goal : Small new}
    (outer : Map middle old) (inner : Map new middle) (iso : FibrantIso ((type.reindex outer).reindex inner) goal) :
    fusedCutConversion outer inner iso = FibrantIso.relabel (type.reindex_compose outer inner) rfl iso := by
  unfold fusedCutConversion CutFreeJudgement.reverseIso
  rw [flattenPullback_identityIso_eq_relabel type outer inner]
  exact reverseThen_relabel (type.reindex_compose outer inner) iso

private theorem query_relabel_unital {context : Presheaf.{0}} {registry : Conversions}
    (respects : registry.RespectsUnital) {first next goal : Small context}
    (typeEq : first = next) {oldForm : Derivation context first} {newForm : Derivation context next}
    (same : HEq oldForm.unital newForm.unital) (target : Derivation context goal) {iso : FibrantIso first goal}
    (offered : registry.query oldForm target = some iso) :
    registry.query newForm target = some (FibrantIso.relabel typeEq rfl iso) := by
  cases typeEq
  exact (respects.replay (eq_of_heq same) rfl).symm.trans offered

/-- A registry respecting unital formation supplies the exact
Cartesian fused offer from the staged offer alone. -/
theorem fusedCut_offered_of_unital_registry {old middle new : Presheaf.{0}} {registry : Conversions}
    (respects : registry.RespectsUnital) {type : Small old} (formation : Derivation old type)
    (outer : Map middle old) (inner : Map new middle) {goal : Small new} (target : Derivation new goal)
    {iso : FibrantIso ((type.reindex outer).reindex inner) goal}
    (staged : registry.query (.pull (.pull formation outer) inner) target = some iso) :
    registry.query (.pull formation (inner.thenMap outer)) target = some (fusedCutConversion outer inner iso) := by
  rw [fusedCutConversion_eq_relabel outer inner iso]
  exact query_relabel_unital respects (type.reindex_compose outer inner)
    (Sigma.mk.inj (formation.withType_unital_compose outer inner)).2 target staged

/-- A successful staged offer in the unital registry produces the
original fully checked fusion certificate. -/
def CutFusionPremises.ofUnitalRegistry {first : Lexical.SubstitutionContext} {new : Presheaf.{0}}
    {target : Telescope new n}
    {words : LexicalSubstitution first.m first.target.dimensionCount n target.dimensionCount}
    (geometry : LexicalSubstitution.Geometry first.target target words) {host : Host}
    (respects : host.lexical.conversions.RespectsUnital) {body : CutSource first.source first.sourceDecls}
    {reading : SurfaceReading first.source} (checked : Derives host body reading) (goal : ExpectedType new)
    (iso : FibrantIso ((reading.type.reindex first.geometry.map).reindex geometry.map) goal.type)
    (staged : host.lexical.conversions.query (.pull (.pull reading.formation first.geometry.map) geometry.map) goal.form = some iso) :
    CutFusionPremises target geometry host body goal :=
  ⟨reading, checked, iso, staged,
    fusedCut_offered_of_unital_registry respects reading.formation first.geometry.map geometry.map goal.form staged⟩

def fusionReplayComputations : ExactNativeComputations :=
  ⟨nativeFusionRoots, nativeFusionRoots_preservesFormation⟩

theorem NativeCutProof.CompiledReadingConversion.weaken {c : Presheaf.{0}} {s : Telescope c n}
    {first next : SurfaceReading s} {before after : ExactNativeComputations}
    (conversion : CompiledReadingConversion first next before) (includes : before.roots.Subset after.roots) :
    CompiledReadingConversion first next after :=
  conversion.lift id (fun edge => .single (edge.imp (fun move => move.imp id (fun proof => proof.weakenRoots includes))
    (fun move => move.imp id (fun proof => proof.weakenRoots includes))))

/-- Keep the original verified administrative roots and add exactly
the original checked type and code cut fusion rules. -/
def replayableWrittenFusion (host : Host) : RootRelation :=
  ⟨fun first next => (nativeAdministrativeReplayRoots host).moves first next ∨ CutFusionRoot host first next⟩

theorem replayableWrittenFusion_sound (host : Host) : RootSound (replayableWrittenFusion host) host := by
  rintro _ _ _ _ _ _ (administrative | fusion)
  · exact (nativeAdministrativeReplayRoots_replayNatively host administrative).admitted.toEquality
      (checkedScriptComputations_sound host)
  · obtain ⟨actual⟩ := fusion.exact
    exact .principal actual

theorem replayableWrittenFusion_replays (host : Host) :
    RootsReplayNatively host (replayableWrittenFusion host) fusionReplayComputations (replayableWrittenFusion host) := by
  intro c n s decls first next edge
  refine ⟨.root edge, ?_⟩
  intro read checked
  rcases edge with administrative | fusion
  · obtain ⟨result, accepted, native⟩ := (nativeAdministrativeReplayRoots_replayNatively host administrative).recheck checked
    exact ⟨result, accepted, native.weaken (after := fusionReplayComputations) Or.inl⟩
  · obtain ⟨actual, native⟩ := fusion.replays_nativeExtension
    exact ⟨actual.after, actual.targetAt, sameReading actual.sourceAt checked ▸ native⟩

theorem replayableWrittenFusion_includesEndpoints (host : Host) : IncludesEndpointRepair (replayableWrittenFusion host) host :=
  fun move => .inl (nativeAdministrativeReplayRoots_includeEndpoints host move)

variable {c : Presheaf.{0}} {n : Nat} {s : Telescope c n} {decls : VariableDeclarations s} {host : Host}

/-- Every occurrence of a checked written fusion replays in the same
full range of term contexts as the previous administrative roots.
The recheck includes dependent walls and exposed eliminator heads. -/
theorem ContextStep.replay_with_nativeFusion {first next : CutSource s decls}
    (move : ContextStep (replayableWrittenFusion host) first next) :
    CheckedNativeReplay host first next fusionReplayComputations (replayableWrittenFusion host) :=
  move.replay_native_allContexts (replayableWrittenFusion_replays host)

/-- A finite script conversion may use either direction of the
contextual rules and witnessed endpoint shortcuts. The latter expand
into the prior checked endpoint repair and the original competing
step, now including a competing cut fusion. -/
theorem fusionScriptConversion_replays {first next : ScriptClass s decls}
    (path : ScriptClassConversion (withReplayableCutShortcuts (replayableWrittenFusion host) host) first next)
    {read : SurfaceReading s} (checked : readScriptClass host first = some read) :
    ∃ result, readScriptClass host next = some result ∧ CompiledReadingConversion read result fusionReplayComputations := by
  have expanded : ScriptClassConversion (replayableWrittenFusion host) first next := by
    apply path.of_root_expansions
    intro c n s decls before after root
    rcases root with old | shortcut
    · exact .single (.inl (.root (.inl old)))
    · exact endpointCutShortcut_expand shortcut (replayableWrittenFusion_includesEndpoints host)
  exact expanded.replay_nativeWith (replayableWrittenFusion_replays host) (replayableWrittenFusion_sound host) checked

/-- The literal rechecked compiler outputs and any of their exact
native traces lie in the same conversion class of the explicit
native fusion extension. -/
theorem fusionScriptConversion_replays_exactTraces {first next : CutSource s decls}
    (path : ScriptClassConversion (withReplayableCutShortcuts (replayableWrittenFusion host) host)
      (scriptClass first) (scriptClass next))
    {read : SurfaceReading s} (checked : Derives host first read) :
    ∃ result, Derives host next result ∧ CompiledReadingConversion read result fusionReplayComputations ∧
      ∀ (left : ExactNativeTrace read first.explicitCuts) (right : ExactNativeTrace result next.explicitCuts),
        SymmetricConversion NativeWithCutFusion left.atProof right.atProof := by
  obtain ⟨result, rechecked, native⟩ := fusionScriptConversion_replays path checked.accepts
  refine ⟨result, eliminate_reflects host next result rechecked, native, ?_⟩
  intro left right
  exact (NativeCutProof.symmetricNativeFusion_of_structural left.reaches_compiled).trans
    (native.trans (NativeCutProof.symmetricNativeFusion_of_structural right.reaches_compiled).reverse)

end NatCubical.Glue.Sections.ReflectedTelescope.DependentPiSigma.LexicalRussell.Direct.CutSource
