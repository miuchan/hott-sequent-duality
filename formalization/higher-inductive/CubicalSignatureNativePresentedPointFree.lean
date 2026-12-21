import CubicalSignatureNativeWidePointObstruction
import CubicalSignatureNativeRelativeKanSmallness

namespace NatCubical.Glue.Sections.SignatureNativePresentedPointFree

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Morphism external)
open SignatureNativePrefixUniverseShapes (weaken)
open SignatureNativePrefixBoundarySystems (empty)
open SignatureNativeMixedCodeLineEvaluated (declared_paths)
open SignatureNativePrefixEndpointTotals (Motions ofExact)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths)
open SignatureNativePrefixGuardedEndpoints (Rule Model Arrow category)
open SignatureNativeGuardedCellCorners (onePoint)
open SignatureNativePrefixCodeLineEndpointSubstitution (reindex exactPaths change_reads)
open SignatureNativeRelativeKanSmallness (Presentation)
open SignatureNativeWidePointObstruction (declarationArity earlier originalEndpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CertifiedRoofEndpointChange (StrictAdjunction)
open GuardedDerivedInitiality (Initial)

universe u

noncomputable section

/-- The opened parameter profile is discrete at every cube rank. -/
def profile (L : Type (u+1)) : Context.{u} where
  At _ := L
  restrict label _ := label
  identity _ := rfl
  compose _ _ _ := rfl
  congruent _ _ _ _ := rfl

private abbrev unit : Context.{u} := onePoint.{u+1}

private theorem unit_eq {d : Nat} (first next : unit.{u}.At d) : first = next :=
  Subsingleton.elim (α := PUnit.{u+2}) first next

variable {B : Context.{u}} (before : Prefix B) (L : Type (u+1))

abbrev arity := external (earlier before).paths (profile L)

def result : Morphism (arity before L) (weaken (declarationArity before) (declarationArity before)) where
  map _ := ⟨fun _ => PUnit.unit, fun _ _ => rfl⟩
  natural _ := rfl
  preserves _ := Map.equal_of_apply_eq fun _ => rfl

abbrev endpoint := reindex (originalEndpoint before) (result before L)
abbrev endpointPaths : ExactPaths (endpoint before L) :=
  exactPaths (originalEndpoint before) (result before L) (declared_paths before (declarationArity before))

private def ruleAt (entry : Endpoint (arity before L)) (motion : Motions entry) : Rule entry motion where
  profile := profile L
  input := arity before L
  parameter := Morphism.id _
  face := empty _
  result := Morphism.id _
  boundary := {
    map _ := ⟨fun point => (Extent.empty_elim point.property).elim, fun point _ => (Extent.empty_elim point.property).elim⟩
    natural _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim
    preserves _ := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim }
  describes := Morphism.ext (funext fun _ => Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim)

abbrev rule := ruleAt before L (endpoint before L) (ofExact (endpoint before L) (endpointPaths before L))

abbrev Models := category (rule before L)

private abbrev read {X : Model (rule before L)} :=
  ((originalEndpoint before).family X.old).family.reindexFamilyMap ((result before L).map X.old)

/-- Read every constructor argument in the original chosen result
    universe, removing only the opened parameter coordinate. -/
def points (X : Model (rule before L)) : Map (profile L) X.old.total :=
  X.value.thenMap (read before L).value

theorem points_map {X Y : Model (rule before L)} (f : Arrow X Y) :
    (points before L X).thenMap f.old.value.value = points before L Y :=
  (congrArg (fun map => X.value.thenMap map) (change_reads (originalEndpoint before) (result before L) f.old).symm).trans
    (congrArg (fun map => map.thenMap (read before L (X := Y)).value) f.preserves)

private def arrowOfPoints {X Y : Model (rule before L)} (old : SignatureNativePrefixUniverseModels.Arrow X.old Y.old)
    (preserves : (points before L X).thenMap old.value.value = points before L Y) : Arrow X Y where
  old := old
  preserves := by
    apply Map.equal_of_apply_eq
    intro d label
    apply ((originalEndpoint before).family Y.old).family.reindexLift ((result before L).map Y.old) |>.ext
    · exact ((endpoint before L).change old).over (X.value.apply label) |>.trans
        ((congrArg (fun map => map.apply label) X.over).trans ((congrArg (fun map => map.apply label) Y.over).symm))
    · exact (congrArg (fun map => map.apply (X.value.apply label))
        (change_reads (originalEndpoint before) (result before L) old)).trans
          (congrArg (fun map => map.apply label) preserves)

/-- The chosen discrete Kan family on an arbitrary small label set.
    The whole side label is forced by the original lower-wall equation. -/
def discrete (A : Context.{u}) (J : Type u) : Fibrant.{u+1,u} A where
  family := {
    fibre _ := J
    restrict label _ := label
    identity _ := HEq.rfl
    compose _ _ _ := HEq.rfl
    congruent _ _ _ _ := HEq.rfl }
  kan := {
    compose box _ := ⟨box.upper, box.cap.2⟩
    atUpper _ _ := rfl
    natural box _ sub := Sigma.ext (Box.end_restrict box.parameter sub true) HEq.rfl
    full box _ active := by
      refine Sigma.ext ?_ ?_
      · have names := box.sideAt CubeSub.identity active
        rw [cube_lift_identity, A.identity] at names
        exact congrArg (fun point => A.restrict point (CubeSub.close true)) names.symm
      · exact heq_of_eq (congrArg (fun value : Sigma (fun _ : A.At _ => J) => value.2)
          (box.lower CubeSub.identity active)).symm }

variable (names : Presentation.{u,u+1} L)

/-- A small surjective presentation suffices. Quotient names by equality
    of what they read, so each actual label becomes one generator. -/
def freeAt (source : before.models.Obj) : Model (rule before L) where
  old := ⟨source, discrete unit.{u} names.Carrier⟩
  value := ⟨fun label => ⟨label, names.encode label⟩, fun _ _ => rfl⟩
  over := rfl
  onBoundary := Map.equal_of_apply_eq fun point => (Extent.empty_elim point.property).elim

theorem free_points (source : before.models.Obj) {d : Nat} (label : L) :
    names.decode (((points before L (freeAt before L names source)).apply (d := d) label).2) = label :=
  names.decode_encode label

variable {source : before.models.Obj} (target : Model (rule before L))
  (previous : before.models.Hom source target.old.old)

private def liftTotal : Map (freeAt before L names source).old.total target.old.total where
  apply point := (points before L target).apply (names.decode point.2)
  natural point sub := (points before L target).natural (names.decode point.2) sub

/-- Extend the specified map of old models by assigning each generator
    the target's exact constructor value at the same label. -/
def lift : Arrow (freeAt before L names source) target :=
  arrowOfPoints before L ⟨previous, ⟨liftTotal before L names (source := source) target, fun _ => unit_eq _ _⟩⟩
    (Map.equal_of_apply_eq fun label => congrArg (points before L target).apply (names.decode_encode label))

theorem lift_over : (lift before L names target previous).old.old = previous := rfl

theorem lift_unique (candidate : Arrow (freeAt before L names source) target)
    (over : candidate.old.old = previous) : candidate = lift before L names target previous := by
  apply Arrow.ext
  apply SignatureNativePrefixUniverseModels.Arrow.ext over
  apply Map.equal_of_apply_eq
  intro d point
  have namesPoint : (points before L (freeAt before L names source)).apply (names.decode point.2) = point :=
    Sigma.ext (unit_eq _ _) (heq_of_eq (names.encode_decode point.2))
  change candidate.old.value.value.apply point = (points before L target).apply (d := d) (names.decode point.2)
  exact (congrArg candidate.old.value.value.apply namesPoint.symm).trans
    (congrArg (fun map => map.apply (d := d) (names.decode point.2)) (points_map before L candidate))

def forget : Functor (Models before L) before.models :=
  (SignatureNativePrefixGuardedEndpoints.forget (rule before L)).comp
    (SignatureNativePrefixUniverseModels.forget (declarationArity before))

def free : Functor before.models (Models before L) where
  obj := freeAt before L names
  map previous := lift before L names _ previous
  map_id source := (lift_unique before L names _ _ (Arrow.id (freeAt before L names source)) rfl).symm
  map_comp {_ Y Z} first next :=
    (lift_unique before L names (freeAt before L names Z) (before.models.thenDo first next)
      ((lift before L names (freeAt before L names Y) first).thenMap
        (lift before L names (freeAt before L names Z) next)) rfl).symm

def adjunction : StrictAdjunction (free before L names) (forget before L) where
  raise arrow := arrow.old.old
  lower previous := lift before L names _ previous
  lower_raise arrow := (lift_unique before L names _ _ arrow rfl).symm
  raise_lower _ := rfl
  pre first next := (lift_unique before L names _ _ (((free before L names).map first).thenMap (lift before L names _ next)) rfl).symm
  post first next := (lift_unique before L names _ _ ((lift before L names _ first).thenMap next) rfl).symm

def initial (old : Initial (D := before.models) source) : Initial (D := Models before L) (freeAt before L names source) where
  arrow target := lift before L names target (old.arrow target.old.old)
  unique target candidate := lift_unique before L names target _ candidate (old.unique target.old.old candidate.old.old)


section Checked

open SignatureKaposiKovacsSyntax (Host Scope checkSignature)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixUniverseSource (universeEntry checks_universe_variable)
open SignatureNativeAlgebraFieldMaps (CodeEntry)
open SignatureKaposiKovacsLargeGuardedFields (universeGraph)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration unitTerminal next finish bind)
open SignatureNativePrefixEndpointPathNames (ofExactPaths)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineTerminal (unit_reindex)
open SignatureNativeCheckedMixedTelescope (Checked)
open GuardedDerivedInitiality (nerveContraction)

abbrev openedScope : Scope.{u} := (Scope.empty (profile L)).bind .universeType

def openedSite : Site (earlier before).paths (openedScope L) where
  input := arity before L
  generated := .fixed (profile L)
  parameter := Morphism.id _
  chart X := (universeGraph (Map.identityMap (profile L)) ((endpoint before L).family X).classify).lift
  over X := (universeGraph (Map.identityMap (profile L)) ((endpoint before L).family X).classify).lift_over

variable (host : Host.{u})

private theorem reads_universe (X : (earlier before).models.Obj) :
    ((openedSite before L).chart X).thenMap (universeEntry (scope := Scope.empty (profile L))).code.name =
      ((endpoint before L).family X).classify :=
  CodeEntry.fresh_name (scope := Scope.empty (profile L))
    (universeGraph (Map.identityMap (profile L)) ((endpoint before L).family X).classify)

def openedMeaning : Meaning host (openedSite before L) (.variable 0) :=
  ⟨(universeEntry (scope := Scope.empty (profile L))).code, checks_universe_variable host,
    Action.ofEndpoint (openedSite before L) (endpoint before L) (fun X => (reads_universe before L X).symm)⟩

theorem openedMeaning_endpoint : (openedMeaning before L host).endpoint = endpoint before L :=
  Action.ofEndpoint_exact (openedSite before L) (endpoint before L) (fun X => (reads_universe before L X).symm)

abbrev checkedPaths : ExactPaths (openedMeaning before L host).endpoint :=
  (openedMeaning_endpoint before L host).symm ▸ endpointPaths before L

abbrev checkedMotions := ofExact (openedMeaning before L host).endpoint (checkedPaths before L host)
abbrev checkedBoundary := Boundary.unconstrained (openedMeaning before L host) (checkedMotions before L host)

private def support :
    SignatureNativePrefixCodeLineMatchingGlue.EndpointSupport (earlier before) (endpoint before L) :=
  reindexSupport (result before L) (originalEndpoint before)
    ((earlier before).generated_supported (.fixed (profile L)))
    (before.universe_weaken_supported (S := declarationArity before) (before.generated_supported (.fixed unit)))
    (before.universe_total_supported (before.generated_supported (.fixed unit)))

def checkedDeclaration : Declaration _ _ (checkedBoundary before L host) where
  naming := ofExactPaths _ (checkedPaths before L host)
  fibres := unitTerminal (checkedBoundary before L host) <|
    (congrArg (fun named => named.family (earlier before).terminal.obj) (openedMeaning_endpoint before L host)).trans
      (unit_reindex ((result before L).map (earlier before).terminal.obj))
  support := (openedMeaning_endpoint before L host).symm ▸ support before L

abbrev installed := next (checkedDeclaration before L host)

def checkedTape : Checked (P := earlier before) (Q := installed before L host) host (openedSite before L)
    [.decode (.variable 0)] (bind (checkedDeclaration before L host)) :=
  .field (.known (openedMeaning before L host)) (checkedMotions before L host) (checkedBoundary before L host)
    (checkedDeclaration before L host) (.nil _)

theorem raw_checks :
    checkSignature host (openedScope L) [.decode (.variable 0)] = some (finish (openedMeaning before L host)) :=
  (checkedTape before L host).checks

private theorem models_retag {first last : Endpoint (arity before L)} (same : first = last)
    (paths : ExactPaths last) :
    category (ruleAt before L first (ofExact first (same.symm ▸ paths))) =
      category (ruleAt before L last (ofExact last paths)) := by
  cases same
  rfl

theorem checkedModels_eq : (installed before L host).models = Models before L :=
  models_retag before L (openedMeaning_endpoint before L host) (endpointPaths before L)

def checkedInitial (names : Presentation.{u,u+1} L) {source : before.models.Obj}
    (old : Initial (D := before.models) source) :
    Σ model : (installed before L host).models.Obj, Initial (D := (installed before L host).models) model :=
  (checkedModels_eq before L host).symm ▸ ⟨freeAt before L names source, initial before L names old⟩

/-- The actual checked prefix has an initial model when the starting
    native two-sort prefix is initialized by its empty model. -/
def nativeInitial (names : Presentation.{u,u+1} L) :
    Σ model : (installed (Prefix.native B) L host).models.Obj,
      Initial (D := (installed (Prefix.native B) L host).models) model :=
  checkedInitial (Prefix.native B) L host names (SignatureNativeDependentSortInitiality.emptyInitial B)

def checkedRoofContraction (names : Presentation.{u,u+1} L)
    (target : (installed (Prefix.native B) L host).models.Obj) :=
  nerveContraction (nativeInitial (B := B) L host names).2
    (installed (Prefix.native B) L host).Marked
    ((installed (Prefix.native B) L host).identityMarked (nativeInitial (B := B) L host names).1)
    target

end Checked

/-- An already lower-universe label set gives a presentation of its
    literal lift into the ambient external context. -/
def liftedNames (J : Type u) : Presentation.{u,u+1} (ULift.{u+1,u} J) :=
  ⟨J, ULift.up, fun point => ⟨point.down, rfl⟩⟩


/-- Applying the construction to the original wide label type gives
    the same native model category used by the size obstruction. -/
theorem wide_models :
    Models before SignatureNativeWidePointObstruction.Label.{u} =
      SignatureNativeWidePointObstruction.Models before :=
  rfl

/-- The former wide labels fit as literal generators when the result
    universe increases by one level. -/
def raisedWideInitial {base : Context.{u+1}} (host : SignatureKaposiKovacsSyntax.Host.{u+1}) :=
  nativeInitial (B := base) (ULift.{u+2,u+1} SignatureNativeWidePointObstruction.Label.{u}) host
    (liftedNames SignatureNativeWidePointObstruction.Label.{u})

end
end NatCubical.Glue.Sections.SignatureNativePresentedPointFree
