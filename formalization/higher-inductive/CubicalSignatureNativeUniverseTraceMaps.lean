import CubicalSignatureNativeRelativeTraceComposition
import CubicalSignatureNativeUniverseMappingPaths
import CubicalSignatureAdaptiveCoverLifting

namespace NatCubical.Glue.Sections.SignatureNativeUniverseTraceMaps

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawType)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsLargeGuardedFields (Graph universeGraph universeName)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureMixedDependentChoices (OverMap split join split_join)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureNativeFieldCubes (Trace tracesOver)
open SignatureNativeFieldAnchors (Environment)
open SignatureAlgebraMapCubes (At)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

abbrev scope (model : UniverseField.{u}) : Scope.{u} := Scope.empty model.base

abbrev tail (host : Host.{u}) (model : UniverseField.{u}) : Fields host ((scope model).bind .universeType) [] :=
  .empty _

abbrev fields (host : Host.{u}) (model : UniverseField.{u}) : Fields host (scope model) [.typeUniverse] :=
  .extend .universeType (.typeUniverse _) (tail host model)

abbrev graph (model : UniverseField.{u}) : Graph .universeType (Map.identityMap (scope model).total) :=
  universeGraph (Map.identityMap model.base) model.code

def chart (host : Host.{u}) (model : UniverseField.{u}) :
    OverMap (basePrefix (fields host model)) (Map.identityMap (scope model).total) :=
  join (formed := TypeForm.universeType (Γ := (scope model).total)) (basePrefix (tail host model))
    (graph model) ⟨(graph model).lift, rfl⟩

abbrev graphAt (host : Host.{u}) (model : UniverseField.{u}) :=
  (split (formed := TypeForm.universeType (Γ := (scope model).total)) (basePrefix (tail host model)) (chart host model)).1

abbrev actual (host : Host.{u}) (model : UniverseField.{u}) : UniverseField.{u} :=
  ⟨model.base, universeName (graphAt host model)⟩

theorem graphAt_eq (host : Host.{u}) (model : UniverseField.{u}) : graphAt host model = graph model :=
  congrArg Sigma.fst (split_join (basePrefix (tail host model)) (graph model) ⟨(graph model).lift, rfl⟩)

theorem actual_eq (host : Host.{u}) (model : UniverseField.{u}) : actual host model = model :=
  congrArg (fun original => UniverseField.mk model.base (universeName original)) (graphAt_eq host model)

variable {sourceHost targetHost : Host.{u}} {source target : UniverseField.{u}}
  (change : Map source.base target.base)

def initial : SignatureNativeAlgebraFieldMaps.Environment (first := scope source) (next := scope target)
    (Map.identityMap source.base) (Map.identityMap target.base) change :=
  fun _ => none

abbrev emptyAt (rank : Nat) : Environment (first := scope source) (next := scope target)
    (Map.identityMap source.base) (Map.identityMap target.base) change rank :=
  Environment.ofFixed (first := scope source) (next := scope target) rank (initial change)

abbrev SingleTrace (rank : Nat) :=
  Trace (fields sourceHost source) (fields targetHost target) (chart sourceHost source) (chart targetHost target) (emptyAt change rank)

abbrev FamilyCube (rank : Nat) :=
  At (source := actual sourceHost source) (target := actual targetHost target) change rank

variable {change}

def write {rank : Nat} (cube : FamilyCube (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank :=
  .extend (.universe cube) (.empty _ _ _)

def read {rank : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    FamilyCube (sourceHost := sourceHost) (targetHost := targetHost) change rank := by
  cases trace with
  | extend step tail =>
    cases step with
    | «universe» value => exact value

theorem read_write {rank : Nat} (cube : FamilyCube (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    read (write cube) = cube := rfl

theorem write_read {rank : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    write (read trace) = trace := by
  cases trace with
  | extend step tail => cases step; cases tail; rfl

theorem read_restrict {rank degree : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank)
    (sub : CubeSub rank degree) :
    read (trace.restrict sub) = SignatureAlgebraMapCubes.restrict (read trace) sub := by
  cases trace with
  | extend step tail => cases step; rfl

theorem write_restrict {rank degree : Nat} (cube : FamilyCube (sourceHost := sourceHost) (targetHost := targetHost) change rank)
    (sub : CubeSub rank degree) :
    (write cube).restrict sub = write (SignatureAlgebraMapCubes.restrict cube sub) := by
  let limited := (write cube).restrict sub
  exact (write_read limited).symm.trans (congrArg write (read_restrict (write cube) sub))

theorem read_thenMap {lastHost : Host.{u}} {last : UniverseField.{u}} {after : Map target.base last.base} {rank : Nat}
    (before : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank)
    (next : SingleTrace (sourceHost := targetHost) (targetHost := lastHost) after rank) :
    read (before.thenMap next) = SignatureAlgebraMapCubes.thenMap (read before) (read next) := by
  cases before with
  | extend firstHead firstTail =>
    cases firstHead with
    | «universe» _ =>
      cases next with
      | extend nextHead nextTail =>
        cases nextHead
        rfl

abbrev space (sourceHost targetHost : Host.{u}) (source target : UniverseField.{u}) (change : Map source.base target.base) :=
  tracesOver (chart sourceHost source) (chart targetHost target) change (initial change)

def unbundle {rank : Nat} (value : (space sourceHost targetHost source target change).At rank) :
    SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank :=
  cast (congrArg (fun env =>
    Trace (fields sourceHost source) (fields targetHost target) (chart sourceHost source) (chart targetHost target) env)
    value.property) value.val.2

def bundle {rank : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    (space sourceHost targetHost source target change).At rank :=
  ⟨⟨emptyAt change rank, trace⟩, rfl⟩

theorem unbundle_bundle {rank : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    unbundle (bundle trace) = trace := rfl

theorem bundle_unbundle {rank : Nat} (value : (space sourceHost targetHost source target change).At rank) :
    bundle (unbundle value) = value := by
  obtain ⟨⟨env, trace⟩, exactEnv⟩ := value
  cases exactEnv
  rfl

theorem bundle_restrict {rank degree : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank)
    (sub : CubeSub rank degree) :
    (space sourceHost targetHost source target change).restrict (bundle trace) sub = bundle (trace.restrict sub) := rfl

theorem unbundle_restrict {rank degree : Nat} (value : (space sourceHost targetHost source target change).At rank)
    (sub : CubeSub rank degree) :
    unbundle ((space sourceHost targetHost source target change).restrict value sub) = (unbundle value).restrict sub := by
  obtain ⟨⟨env, trace⟩, exactEnv⟩ := value
  cases exactEnv
  rfl

variable (sourceHost targetHost source target change)

def actualIso : Iso (space sourceHost targetHost source target change)
    (SignatureAlgebraMapCubes.maps (source := actual sourceHost source) (target := actual targetHost target) change) where
  forward := ⟨fun value => read (unbundle value), fun value sub =>
    (read_restrict (unbundle value) sub).symm.trans (congrArg read (unbundle_restrict value sub).symm)⟩
  backward := ⟨fun cube => bundle (write cube), fun cube sub =>
    (bundle_restrict (write cube) sub).trans (congrArg bundle (write_restrict cube sub))⟩
  backward_forward value := (congrArg bundle (write_read (unbundle value))).trans (bundle_unbundle value)
  forward_backward cube := (congrArg read (unbundle_bundle (write cube))).trans (read_write cube)

private theorem actualMaps_eq :
    SignatureAlgebraMapCubes.maps (source := actual sourceHost source) (target := actual targetHost target) change =
      SignatureAlgebraMapCubes.maps (source := source) (target := target) change := by
  have first := graphAt_eq sourceHost source
  have next := graphAt_eq targetHost target
  exact (congrArg (fun a : Graph .universeType (Map.identityMap (scope source).total) =>
    SignatureAlgebraMapCubes.maps (source := ⟨source.base, universeName a⟩)
      (target := actual targetHost target) change) first).trans
      (congrArg (fun b : Graph .universeType (Map.identityMap (scope target).total) =>
        SignatureAlgebraMapCubes.maps (source := source) (target := ⟨target.base, universeName b⟩) change) next)

/-- For the actually checked single-universe signature with prescribed empty incoming anchors, the
    original recursive comparison presheaf is exactly the full decoded map presheaf. -/
def iso : Iso (space sourceHost targetHost source target change)
    (SignatureAlgebraMapCubes.maps (source := source) (target := target) change) :=
  actualMaps_eq sourceHost targetHost source target change ▸ actualIso sourceHost targetHost source target change

section Normalized

private theorem chartCode_eq (host : Host.{u}) (model : UniverseField.{u}) :
    (actual host model).code = model.code :=
  congrArg (fun a : Graph .universeType (Map.identityMap (scope model).total) => universeName a) (graphAt_eq host model)

private def retag {X Y : Context.{u}} {a a' : Map X russellUniverse.{u}} {b b' : Map Y russellUniverse.{u}}
    {move : Map X Y} {rank : Nat}
    (left : a = a') (right : b = b') (value : At (source := ⟨X,a⟩) (target := ⟨Y,b⟩) move rank) :
    At (source := ⟨X,a'⟩) (target := ⟨Y,b'⟩) move rank :=
  left ▸ right ▸ value

private theorem retag_inverse {X Y : Context.{u}} {a a' : Map X russellUniverse.{u}} {b b' : Map Y russellUniverse.{u}}
    {move : Map X Y} {rank : Nat}
    (left : a = a') (right : b = b') (value : At (source := ⟨X,a⟩) (target := ⟨Y,b⟩) move rank) :
    retag left.symm right.symm (retag left right value) = value := by
  cases left
  cases right
  rfl

private theorem retag_then {X Y Z : Context.{u}}
    {a a' : Map X russellUniverse.{u}} {b b' : Map Y russellUniverse.{u}} {c c' : Map Z russellUniverse.{u}}
    {f : Map X Y} {g : Map Y Z} {rank : Nat} (left : a = a') (shared : b = b') (right : c = c')
    (one : At (source := ⟨X,a⟩) (target := ⟨Y,b⟩) f rank)
    (two : At (source := ⟨Y,b⟩) (target := ⟨Z,c⟩) g rank) :
    retag left right (SignatureAlgebraMapCubes.thenMap one two) =
      SignatureAlgebraMapCubes.thenMap (retag left shared one) (retag shared right two) := by
  cases left
  cases shared
  cases right
  rfl

variable {sourceHost targetHost source target change}

def encode {rank : Nat} (cube : At (source := source) (target := target) change rank) :
    SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank :=
  write (retag (chartCode_eq sourceHost source).symm (chartCode_eq targetHost target).symm cube)

def decode {rank : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    At (source := source) (target := target) change rank :=
  retag (chartCode_eq sourceHost source) (chartCode_eq targetHost target) (read trace)

theorem decode_encode {rank : Nat} (cube : At (source := source) (target := target) change rank) :
    decode (encode (sourceHost := sourceHost) (targetHost := targetHost) cube) = cube :=
  retag_inverse (chartCode_eq sourceHost source).symm (chartCode_eq targetHost target).symm cube

theorem encode_decode {rank : Nat} (trace : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank) :
    encode (decode trace) = trace :=
  (congrArg write (retag_inverse (chartCode_eq sourceHost source) (chartCode_eq targetHost target) (read trace))).trans
    (write_read trace)

theorem decode_thenMap {lastHost : Host.{u}} {last : UniverseField.{u}} {after : Map target.base last.base} {rank : Nat}
    (before : SingleTrace (sourceHost := sourceHost) (targetHost := targetHost) change rank)
    (next : SingleTrace (sourceHost := targetHost) (targetHost := lastHost) after rank) :
    decode (before.thenMap next) = SignatureAlgebraMapCubes.thenMap (decode before) (decode next) :=
  (congrArg (retag (chartCode_eq sourceHost source) (chartCode_eq lastHost last)) (read_thenMap before next)).trans
    (retag_then (chartCode_eq sourceHost source) (chartCode_eq targetHost target) (chartCode_eq lastHost last)
      (read before) (read next))

end Normalized

section Factorization

open SignatureNativeUniverseMappingPaths (model nativeGraph nativeLast nativeGraph_last)

variable (host : Host.{u}) {B : Context.{u}} {a b : Map B russellUniverse.{u}}
  (f : UniverseField.MapOver ⟨B,a⟩ ⟨B,b⟩ (Map.identityMap B))

/-- The graph and right leg of the native mapping path compose to the original map
    within the actual checked one-universe comparison. -/
theorem mappingPath_factor_trace :
    (encode (sourceHost := host) (targetHost := host)
      (SignatureAlgebraMapCubes.constant (source := ⟨B,a⟩) (target := model f) (rank := 0) (nativeGraph f))).thenMap
      (encode (sourceHost := host) (targetHost := host)
        (SignatureAlgebraMapCubes.constant (source := model f) (target := ⟨B,b⟩) (rank := 0) (nativeLast f))) =
      encode (sourceHost := host) (targetHost := host)
        (SignatureAlgebraMapCubes.constant (source := ⟨B,a⟩) (target := ⟨B,b⟩) (rank := 0) f) := by
  let graphCube := SignatureAlgebraMapCubes.constant (source := ⟨B,a⟩) (target := model f) (rank := 0) (nativeGraph f)
  let projectionCube := SignatureAlgebraMapCubes.constant (source := model f) (target := ⟨B,b⟩) (rank := 0) (nativeLast f)
  let firstMap := encode (sourceHost := host) (targetHost := host) graphCube
  let nextMap := encode (sourceHost := host) (targetHost := host) projectionCube
  let original := SignatureAlgebraMapCubes.constant (source := ⟨B,a⟩) (target := ⟨B,b⟩) (rank := 0) f
  let combined : SingleTrace (sourceHost := host) (targetHost := host) (source := ⟨B,a⟩) (target := ⟨B,b⟩)
      (Map.identityMap B) 0 := firstMap.thenMap nextMap
  have readCombined : decode (sourceHost := host) (targetHost := host) (source := ⟨B,a⟩) (target := ⟨B,b⟩)
      (change := Map.identityMap B) combined = original := by
    let joinCubes (first : At (source := ⟨B,a⟩) (target := model f) (Map.identityMap B) 0)
        (next : At (source := model f) (target := ⟨B,b⟩) (Map.identityMap B) 0) :
        At (source := ⟨B,a⟩) (target := ⟨B,b⟩) (Map.identityMap B) 0 :=
      SignatureAlgebraMapCubes.thenMap first next
    have firstRead : decode firstMap = graphCube := decode_encode (sourceHost := host) (targetHost := host) graphCube
    have nextRead : decode nextMap = projectionCube := decode_encode (sourceHost := host) (targetHost := host) projectionCube
    have reads : decode combined = joinCubes (decode firstMap) (decode nextMap) := decode_thenMap firstMap nextMap
    have selected : joinCubes (decode firstMap) (decode nextMap) = joinCubes graphCube projectionCube :=
      (congrArg (fun selected => joinCubes selected (decode nextMap)) firstRead).trans (congrArg (joinCubes graphCube) nextRead)
    have composes : joinCubes graphCube projectionCube = original :=
      (SignatureAlgebraMapCubes.thenMap_constant (nativeGraph f) (nativeLast f)).trans
        (congrArg (SignatureAlgebraMapCubes.constant (source := ⟨B,a⟩) (target := ⟨B,b⟩) (rank := 0)) (nativeGraph_last f))
    exact reads.trans (selected.trans composes)
  exact (encode_decode (sourceHost := host) (targetHost := host) (source := ⟨B,a⟩) (target := ⟨B,b⟩)
    (change := Map.identityMap B) combined).symm.trans
      (congrArg (encode (sourceHost := host) (targetHost := host)) readCombined)

end Factorization

end
end NatCubical.Glue.Sections.SignatureNativeUniverseTraceMaps
