import CubicalSignatureNativeGuardedLocalizedJReflexivity
import CubicalSignatureNativeGuardResolutionExtension
import CubicalSignatureNativePrescribedResolutions
import CubicalSignatureNativePrefixMemberIdentitySemantics
import CubicalSignatureNativePrefixGuardedEndpoints

namespace NatCubical.Glue.Sections.SignatureNativeFullGuardedJReflexivity

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead)
open SignatureNativePrefixExpressions (Morphism indices totals projection)
open SignatureNativeRawLocalizedElaboration (Checked)
open SignatureNativeLocalizedJReflexivity (CheckedRefl)
open SignatureNativePrefixRuleCompilation (guardShape guardInclusion)
open SignatureNativePrefixResolutionDescent (Guard)
open SignatureNativeResolutionLocalization (reindex extend)
open SignatureNativePrescribedResolutions (Prescribed)
open SignatureNativePrefixArityLimits (right lift square lift_left pathShape constantMorphism)
open SignatureNativePrefixGuardedEndpoints (Rule)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {domain first motive method last proof : RawTerm} {type : CodeRead host site domain}
  (earlier : Checked (first := first) (motive := motive) (method := method) (last := last) (proof := proof) type)
  (face : Guard scope.base)

private abbrev oldGuard := guardInclusion site.input site.parameter face
private abbrev guardRoof := SignatureNativeGuardedLocalizedJReflexivity.roof earlier face
private abbrev tableResolution := SignatureNativeGuardResolutionExtension.extend site.parameter face (guardRoof earlier face).resolution
private abbrev baseParameter := (tableResolution earlier face).toArgument.thenMap site.parameter
private abbrev baseGuard := guardInclusion (tableResolution earlier face).arity (baseParameter earlier face) face
private abbrev tabulatedRead := SignatureNativeGuardResolutionExtension.evaluateGuard
  site.parameter face (guardRoof earlier face).resolution
private abbrev toLocalArgument := SignatureNativeGuardResolutionExtension.restrictArgument
  site.parameter face (guardRoof earlier face).resolution

private abbrev global := reindex earlier.evaluate.resolution (tableResolution earlier face).toArgument
private abbrev localProjection := right (oldGuard (site := site) face) earlier.evaluate.resolution.toArgument
private abbrev globalProjection := right (tableResolution earlier face).toArgument earlier.evaluate.resolution.toArgument
private abbrev tabulatedGlobal := (tabulatedRead earlier face).thenMap (localProjection earlier face)

private theorem tabulatedGlobal_over :
    (tabulatedGlobal earlier face).thenMap earlier.evaluate.resolution.toArgument =
      (baseGuard earlier face).thenMap (tableResolution earlier face).toArgument := by
  have agree : (localProjection earlier face).thenMap earlier.evaluate.resolution.toArgument =
      (guardRoof earlier face).resolution.toArgument.thenMap (oldGuard (site := site) face) :=
    Morphism.ext (funext (square (oldGuard (site := site) face) earlier.evaluate.resolution.toArgument)).symm
  exact (congrArg (tabulatedRead earlier face).thenMap agree).trans
    (congrArg (fun move => move.thenMap (oldGuard (site := site) face))
      (SignatureNativeGuardResolutionExtension.evaluate_over site.parameter face (guardRoof earlier face).resolution))

/-- The table's actual original face value names an element of the
    global J denominator over the same full argument. -/
def prescribe : Prescribed (global earlier face) (baseParameter earlier face) face where
  value := lift (tableResolution earlier face).toArgument earlier.evaluate.resolution.toArgument
    (baseGuard earlier face) (tabulatedGlobal earlier face)
    (fun X => congrArg (fun move => move.map X) (tabulatedGlobal_over earlier face).symm)
  over := Morphism.ext (funext (lift_left (tableResolution earlier face).toArgument earlier.evaluate.resolution.toArgument
    (baseGuard earlier face) (tabulatedGlobal earlier face) (fun X => congrArg (fun move => move.map X)
      (tabulatedGlobal_over earlier face).symm)))

/-- The full constructor input retains a global J lift and forces its
    value on the guard to coincide with the root of the guard table. -/
def resolution := extend (tableResolution earlier face) (prescribe earlier face).refine

def argument : Morphism (resolution earlier face).arity site.input := (resolution earlier face).toArgument

def selectJ : Morphism (resolution earlier face).arity earlier.evaluate.resolution.arity :=
  (prescribe earlier face).inclusion.thenMap (globalProjection earlier face)

theorem selectJ_over :
    (selectJ earlier face).thenMap earlier.evaluate.resolution.toArgument = argument earlier face := by
  have base :
      (globalProjection earlier face).thenMap earlier.evaluate.resolution.toArgument =
        (global earlier face).toArgument.thenMap (tableResolution earlier face).toArgument :=
    Morphism.ext (funext (square (tableResolution earlier face).toArgument earlier.evaluate.resolution.toArgument)).symm
  exact congrArg (prescribe earlier face).inclusion.thenMap base

def point : Morphism (resolution earlier face).arity (totals P.paths) := (selectJ earlier face).thenMap earlier.evaluate.read

def index : Morphism (resolution earlier face).arity (indices P.paths) :=
  (argument earlier face).thenMap (SignatureNativeGuardedLocalizedJReflexivity.resultIndex earlier)

theorem point_index : (point earlier face).thenMap (projection P.paths) = index earlier face :=
  (congrArg (selectJ earlier face).thenMap
      (SignatureNativeGuardedLocalizedJReflexivity.result_over_resolution earlier)).trans
    (congrArg (fun move => move.thenMap (SignatureNativeGuardedLocalizedJReflexivity.resultIndex earlier))
      (selectJ_over earlier face))

abbrev parameter := (argument earlier face).thenMap site.parameter
abbrev fullGuard := guardShape (resolution earlier face).arity (parameter earlier face) face

abbrev includeGuard := guardInclusion (resolution earlier face).arity (parameter earlier face) face

/-- The final guard still reads the original guard table at the root. -/
def readTable : Morphism (fullGuard earlier face)
    (SignatureNativeGuardResolutionExtension.guarded site.parameter face (guardRoof earlier face).resolution) where
  map X := ⟨fun cube => ⟨((prescribe earlier face).refine.toArgument.map X).apply cube.val, cube.property⟩,
    fun cube sub => Subtype.ext (((prescribe earlier face).refine.toArgument.map X).natural cube.val sub)⟩
  natural f := Map.equal_of_apply_eq fun cube => Subtype.ext
    (congrArg (fun move => move.apply cube.val) ((prescribe earlier face).refine.toArgument.natural f))
  preserves f := Map.equal_of_apply_eq fun cube => Subtype.ext
    (congrArg (fun move => move.apply cube.val) ((prescribe earlier face).refine.toArgument.preserves f))

def readLocal : Morphism (fullGuard earlier face) (guardRoof earlier face).resolution.arity :=
  (readTable earlier face).thenMap (tabulatedRead earlier face)

theorem readLocal_over :
    (readLocal earlier face).thenMap (guardRoof earlier face).resolution.toArgument =
      (readTable earlier face).thenMap (toLocalArgument earlier face) :=
  congrArg (readTable earlier face).thenMap
    (SignatureNativeGuardResolutionExtension.evaluate_over site.parameter face (guardRoof earlier face).resolution)

theorem same_selected_on_guard :
    (includeGuard earlier face).thenMap (selectJ earlier face) =
      (readLocal earlier face).thenMap (localProjection earlier face) := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d sample
  have exactGuard := (prescribe earlier face).reads sample.val sample.property
  exact congrArg ((globalProjection earlier face).map X).apply exactGuard

/-- The whole guard line is exactly the local read of the written
    reflexivity, not an independently chosen line between its ends. -/
theorem whole_guard :
    ((includeGuard earlier face).thenMap (point earlier face)).thenMap (constantMorphism (totals P.paths)) =
      (readLocal earlier face).thenMap (guardRoof earlier face).read :=
  congrArg (fun map => (map.thenMap earlier.evaluate.read).thenMap (constantMorphism (totals P.paths)))
    (same_selected_on_guard earlier face)

open SignatureNativePrefixIdentityInputs (identityArity prescribed observed line)
open SignatureNativePrefixRelativeIdentityRequests (into into_whole whole)
open SignatureNativePrefixDisplayPresentation (native)

private abbrev over := projection P.paths
private abbrev ends : Bool → Morphism (resolution earlier face).arity (totals P.paths) := fun _ => point earlier face
private theorem typed (side : Bool) : (ends earlier face side).thenMap (over (P := P)) = index earlier face :=
  point_index earlier face

private abbrev diagonal := (point earlier face).thenMap (constantMorphism (totals P.paths))

/-- Name reflexivity of the chosen strict J point in the actual native
    relative identity request, with its strict result index. -/
def named : Morphism (resolution earlier face).arity (identityArity (over (P := P)) (index earlier face) (ends earlier face)) :=
  lift (prescribed (index earlier face) (ends earlier face)) (observed (over (P := P)))
    (Morphism.id (resolution earlier face).arity) (diagonal earlier face) fun X => by
      apply Map.equal_of_apply_eq
      intro d cube
      funext component
      cases component with
      | endpoint side =>
        cases side <;> exact (restrict_weaken_close _ ((point earlier face).map X |>.apply cube) _).symm
      | index =>
        exact ((((over (P := P)).map X).natural ((point earlier face).map X |>.apply cube) CubeSub.weaken).symm.trans
          (congrArg (fun move : Morphism (resolution earlier face).arity (indices P.paths) =>
            (indices P.paths).space X |>.restrict ((move.map X).apply cube) CubeSub.weaken)
            (point_index earlier face))).symm

abbrev presentation := SignatureNativePrefixMemberIdentitySemantics.presentation (native P.paths)
  (index earlier face) (ends earlier face) (typed earlier face)

private abbrev request := (named earlier face).thenMap
  (into (over (P := P)) (index earlier face) (ends earlier face) (typed earlier face))

/-- The boundary member really lies in the compact displayed identity
    over the resolved argument, rather than only in an ambient path shape. -/
def proofValue : Morphism (resolution earlier face).arity (presentation earlier face).packed :=
  (request earlier face).thenMap (presentation earlier face).pack

def decode : Morphism (presentation earlier face).packed (pathShape (totals P.paths)) :=
  (presentation earlier face).unpack.thenMap
    (whole (over (P := P)) (index earlier face) (ends earlier face) (typed earlier face))

theorem proofValue_over :
    (proofValue earlier face).thenMap
      (SignatureNativePrefixEndpointTotals.projection (presentation earlier face).endpoint (presentation earlier face).motions) =
      Morphism.id (resolution earlier face).arity := by
  apply Morphism.ext
  funext X
  apply Map.equal_of_apply_eq
  intro d cube
  exact congrArg (fun map => map.apply ((request earlier face).map X |>.apply cube))
    ((presentation earlier face).backward_over X)

theorem proofValue_decode : (proofValue earlier face).thenMap (decode earlier face) = diagonal earlier face := by
  have before :
      (proofValue earlier face).thenMap (decode earlier face) =
        (request earlier face).thenMap
          (whole (over (P := P)) (index earlier face) (ends earlier face) (typed earlier face)) :=
    congrArg (fun move => ((request earlier face).thenMap move).thenMap
      (whole (over (P := P)) (index earlier face) (ends earlier face) (typed earlier face)))
      (presentation earlier face).pack_unpack
  have proper : (request earlier face).thenMap
      (whole (over (P := P)) (index earlier face) (ends earlier face) (typed earlier face)) =
      (named earlier face).thenMap (line (over (P := P)) (index earlier face) (ends earlier face)) :=
    congrArg (named earlier face).thenMap (into_whole (over (P := P)) (index earlier face) (ends earlier face) (typed earlier face))
  exact before.trans (proper.trans (Morphism.ext (funext fun _ => rfl)))

/-- The strict constructor rule on the full input uses the actual old
    guard and the compact identity at the two resolved J endpoints. -/
def rule : Rule (presentation earlier face).endpoint (presentation earlier face).motions where
  profile := scope.base
  input := (resolution earlier face).arity
  parameter := parameter earlier face
  face := face
  result := Morphism.id _
  boundary := (includeGuard earlier face).thenMap (proofValue earlier face)
  describes := congrArg (includeGuard earlier face).thenMap (proofValue_over earlier face)

/-- Compiling the compact guarded member retains the whole local path
    generated by the original written reflexivity. -/
theorem rule_boundary_decode :
    (rule earlier face).boundary.thenMap (decode earlier face) =
      (readLocal earlier face).thenMap (guardRoof earlier face).read :=
  (congrArg (includeGuard earlier face).thenMap (proofValue_decode earlier face)).trans
    (whole_guard earlier face)

private abbrev namedTable := SignatureNativeGuardResolutionExtension.nameGuard
  site.parameter face (guardRoof earlier face).resolution

private abbrev liftGuard := (namedTable earlier face).thenMap (prescribe earlier face).pinned

private theorem liftGuard_over :
    (liftGuard earlier face).thenMap (prescribe earlier face).refine.toArgument =
      (namedTable earlier face).thenMap (baseGuard earlier face) :=
  congrArg (namedTable earlier face).thenMap (prescribe earlier face).pinned_over

/-- Every original resolved guard cube has a full name whose table is
    made of its own restrictions and whose resolved J point is pinned. -/
def nameGuard : Morphism (guardRoof earlier face).resolution.arity (fullGuard earlier face) where
  map X := ⟨fun cube => ⟨((liftGuard earlier face).map X).apply cube, by
    have same := congrArg (fun map => (map.map X).apply cube) (liftGuard_over earlier face)
    exact (congrArg (fun point => face.Holds (((baseParameter earlier face).map X).apply point)) same).mpr
      (((namedTable earlier face).map X).apply cube).property⟩,
    fun cube sub => Subtype.ext (((liftGuard earlier face).map X).natural cube sub)⟩
  natural f := Map.equal_of_apply_eq fun cube =>
    Subtype.ext (congrArg (fun move => move.apply cube) ((liftGuard earlier face).natural f))
  preserves f := Map.equal_of_apply_eq fun cube =>
    Subtype.ext (congrArg (fun move => move.apply cube) ((liftGuard earlier face).preserves f))

theorem nameGuard_reads :
    (nameGuard earlier face).thenMap (readLocal earlier face) = Morphism.id _ := by
  have table : (nameGuard earlier face).thenMap (readTable earlier face) = namedTable earlier face :=
    Morphism.ext (funext fun X => Map.equal_of_apply_eq fun cube =>
      Subtype.ext (congrArg (fun map => (map.map X).apply cube) (liftGuard_over earlier face)))
  exact (congrArg (fun move => move.thenMap (tabulatedRead earlier face)) table).trans
    (SignatureNativeGuardResolutionExtension.name_evaluate site.parameter face (guardRoof earlier face).resolution)

theorem original_argument :
    ((nameGuard earlier face).thenMap (includeGuard earlier face)).thenMap (argument earlier face) =
      (guardRoof earlier face).resolution.toArgument.thenMap (oldGuard (site := site) face) := by
  have reads : ((readLocal earlier face).thenMap (guardRoof earlier face).resolution.toArgument).thenMap
      (oldGuard (site := site) face) =
      (includeGuard earlier face).thenMap (argument earlier face) :=
    congrArg (fun move => move.thenMap (oldGuard (site := site) face)) (readLocal_over earlier face)
  exact (congrArg (nameGuard earlier face).thenMap reads.symm).trans
    (congrArg (fun move => (move.thenMap (guardRoof earlier face).resolution.toArgument).thenMap
      (oldGuard (site := site) face)) (nameGuard_reads earlier face))

theorem original_boundary :
    ((nameGuard earlier face).thenMap (rule earlier face).boundary).thenMap (decode earlier face) =
      (guardRoof earlier face).read :=
  (congrArg (nameGuard earlier face).thenMap (rule_boundary_decode earlier face)).trans
    (congrArg (fun move => move.thenMap (guardRoof earlier face).read) (nameGuard_reads earlier face))

open SignatureNativePrefixNativeResolvedCall (chosen chosen_at)
open SignatureNativePrefixCheckedBoundaries (onFace)
open SignatureNativePrefixTermExpressions (nativeObservation)
open SignatureBasedSourceReindex (universeRead)

private abbrev originalChosen (X : P.models.Obj) :=
  chosen_at type earlier.start earlier.call earlier.prepared.code.index
    (earlier.prepared.names (chosen type earlier.start earlier.call)) earlier.prepared.method earlier.prepared.typed earlier.represented X

/-- Reuse the literal source checker's chosen filler at each model,
    under the original guard. -/
def chosenGuard (X : P.models.Obj) :
    Map ((onFace site face).input.space X) ((guardRoof earlier face).resolution.arity.space X) where
  apply cube := ⟨(cube, ⟨(cube.val, (originalChosen earlier X).apply cube.val), rfl⟩), rfl⟩
  natural cube sub := Subtype.ext (Prod.ext rfl
    (Subtype.ext (Prod.ext rfl ((originalChosen earlier X).natural cube.val sub))))

theorem chosenGuard_over (X : P.models.Obj) :
    (chosenGuard earlier face X).thenMap ((guardRoof earlier face).resolution.toArgument.map X) =
      Map.identityMap _ := rfl

variable {annotation : RawTerm} (written : CheckedRefl earlier annotation)

/-- On the original guard samples the fully compiled compact identity
    decodes to the exact original written reflexivity proof. -/
theorem original_proof_reads (X : P.models.Obj) {d : Nat} (cube : ((onFace site face).input.space X).At d) :
    (nativeObservation (P := P) X).apply
      (((((nameGuard earlier face).thenMap (rule earlier face).boundary).thenMap (decode earlier face)).map X).apply
        ((chosenGuard earlier face X).apply cube)) =
      (universeRead written.code.name).apply
        (((SignatureNativeLocalizedJReflexivity.identity earlier written).proofDecode.apply
          ((SignatureNativeLocalizedJReflexivity.member earlier written).term.name.apply
            (((onFace site face).chart X).apply cube))).2.value) := by
  let value := ((originalChosen earlier X).thenMap
    ((SignatureNativePrefixNativeResolvedCall.nativeValue type earlier.start earlier.call earlier.prepared.code.index
      (earlier.prepared.names (chosen type earlier.start earlier.call)) earlier.prepared.method earlier.prepared.typed).map X)).apply cube.val
  let decoder := Russell.decoded.reindexFamilyMap written.code.name
  let original := written.point.term.name.apply ((site.chart X).apply cube.val)
  have pathRead := congrArg (fun move => (move.map X).apply ((chosenGuard earlier face X).apply cube)) (original_boundary earlier face)
  have payload := congrArg (fun move => move.apply cube.val)
    (SignatureNativeGuardedLocalizedJReflexivity.selected_observes earlier written X)
  exact (congrArg (nativeObservation X).apply pathRead).trans
    (((nativeObservation X).natural value CubeSub.weaken).symm.trans
      ((congrArg (fun cube => Russell.decoded.total.restrict cube CubeSub.weaken) payload.symm).trans
        ((decoder.value.natural original CubeSub.weaken).trans
          (congrArg (universeRead written.code.name).apply
            (SignatureLexicalReflexivityRecheck.member_cube written.code.name written.point ((site.chart X).apply cube.val))).symm)))

open SignatureNativeGuardedLocalizedJReflexivity (GuardRead)

/-- The full-input compiler returns its actual checked guard packet
    together with the strict compact identity rule. -/
def compile (annotation : RawTerm) :
    Option (GuardRead earlier annotation face ×
      Rule (presentation earlier face).endpoint (presentation earlier face).motions) :=
  (SignatureNativeGuardedLocalizedJReflexivity.read earlier annotation face).map fun result =>
    (result, rule earlier face)

theorem compile_replays :
    compile earlier face annotation =
      some (SignatureNativeGuardedLocalizedJReflexivity.ofChecked earlier written face, rule earlier face) := by
  unfold compile
  rw [SignatureNativeGuardedLocalizedJReflexivity.read_replays earlier written face]
  rfl

theorem compile_exact :
    (compile earlier face annotation).isSome ↔ (SignatureNativeLocalizedJReflexivity.read earlier annotation).isSome := by
  simp only [compile, SignatureNativeGuardedLocalizedJReflexivity.read, Option.isSome_map]

end
end NatCubical.Glue.Sections.SignatureNativeFullGuardedJReflexivity
