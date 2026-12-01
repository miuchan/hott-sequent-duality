import CubicalReflectedTelescope

namespace NatCubical.Glue.Sections.MixedSubstitution

open BoundSides (CubeSub)
open ReflectedTelescope (Telescope Field CertifiedEnv)
open Russell.UATransport (intervalProduct)

/-- A term component at its actual dependent substitution prefix. -/
structure TermField {source target : Presheaf.{0}} (type : Fibrant.{0,0} target)
    (before : Map source target) where
  member : Map source type.family.total
  indexed : ∀ {d} (atSource : source.At d), type.family.projection.apply (member.apply atSource) = before.apply atSource

namespace TermField

variable {source target : Presheaf.{0}} {type : Fibrant.{0,0} target} {before : Map source target}

def sectionMap (field : TermField type before) : Map source (type.reindex before).family.total :=
  ({ prefixContext := target
     type := type
     parameter := before
     member := field.member
     atParameter := field.indexed } : Field source).sectionMap

theorem sectionMap_over (field : TermField type before) (atSource : source.At d) :
    (type.reindex before).family.projection.apply (field.sectionMap.apply atSource) = atSource :=
  (type.family.reindexLift before).lift_parameter atSource (field.member.apply atSource) (field.indexed atSource)

theorem sectionMap_projects (field : TermField type before) :
    field.sectionMap.thenMap (type.family.reindexFamilyMap before).value = field.member := by
  apply Map.equal_of_apply_eq
  intro d atSource
  exact (type.family.reindexLift before).lift_value atSource (field.member.apply atSource) (field.indexed atSource)

def ofMap (type : Fibrant.{0,0} target) (map : Map source type.family.total) :
    TermField type (map.thenMap type.family.projection) :=
  ⟨map, fun _ => rfl⟩

def precompose {new : Presheaf.{0}} (field : TermField type before) (change : Map new source) :
    TermField type (change.thenMap before) :=
  ⟨change.thenMap field.member, fun site => field.indexed (change.apply site)⟩

end TermField

def dimComponent (context : Presheaf.{0}) : Map (intervalProduct context) (representable 1) :=
  ⟨Prod.snd, fun _ _ => rfl⟩

def pairDimension {source target : Presheaf.{0}} (before : Map source target) (coordinate : Map source (representable 1)) :
    Map source (intervalProduct target) where
  apply point := (before.apply point, coordinate.apply point)
  natural point sub := Prod.ext (before.natural point sub) (coordinate.natural point sub)

def insertFace {source target : Presheaf.{0}} (before : Map source target) (face : Face target)
    (active : ∀ {d} (point : source.At d), face.holds (before.apply point)) : Map source face.context where
  apply point := ⟨before.apply point, active point⟩
  natural point sub := Subtype.ext (before.natural point sub)

/-- Each accepted substitution is a finite tree whose dependent term
fields and face certificates refer to its own actual earlier map. -/
inductive Code (source : Presheaf.{0}) : {target : Presheaf.{0}} → {count : Nat} →
    Telescope target count → Map source target → Type 1
  | parameters (map : Map source target) : Code source (.empty target) map
  | term {type : Fibrant.{0,0} target} {before : Map source target} {earlier : Telescope target count}
      (prefixCode : Code source earlier before) (field : TermField type before) :
      Code source (.term earlier type) field.member
  | dimension {before : Map source target} {earlier : Telescope target count}
      (prefixCode : Code source earlier before) (coordinate : Map source (representable 1)) :
      Code source (.dimension earlier) (pairDimension before coordinate)
  | face {before : Map source target} {earlier : Telescope target count} {face : Face target}
      (prefixCode : Code source earlier before) (active : ∀ {d} (point : source.At d), face.holds (before.apply point)) :
      Code source (.face earlier face) (insertFace before face active)

namespace Code

/-- Read the actual structural components of any natural substitution
into a checked telescope. The output reconstructs the given map. -/
def factor {source : Presheaf.{0}} : {target : Presheaf.{0}} → {count : Nat} →
    (telescope : Telescope target count) → (map : Map source target) → Code source telescope map
  | _, _, .empty _, map => .parameters map
  | _, _, .term earlier type, map =>
    let field := TermField.ofMap type map
    .term (factor earlier (map.thenMap type.family.projection)) field
  | _, _, .dimension earlier, map =>
    let before := map.thenMap (ReflectedTelescope.forgetDimension _)
    let coordinate := map.thenMap (dimComponent _)
    let same : pairDimension before coordinate = map :=
      Map.equal_of_apply_eq (fun _ => Prod.ext rfl rfl)
    same ▸ (.dimension (factor earlier before) coordinate)
  | _, _, .face earlier guard, map =>
    let before := map.thenMap (ReflectedTelescope.forgetFace guard)
    let active : ∀ {d} (point : source.At d), guard.holds (before.apply point) :=
      fun point => (map.apply point).property
    let same : insertFace before guard active = map :=
      Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)
    same ▸ (.face (factor earlier before) active)

def precompose {source new : Presheaf.{0}} (change : Map new source) :
    {target : Presheaf.{0}} → {count : Nat} → {telescope : Telescope target count} →
    {map : Map source target} → Code source telescope map → Code new telescope (change.thenMap map)
  | _, _, _, _, .parameters map => .parameters (change.thenMap map)
  | _, _, _, _, .term before field => .term (before.precompose change) (field.precompose change)
  | _, _, _, _, .dimension before coordinate => .dimension (before.precompose change) (change.thenMap coordinate)
  | _, _, _, _, .face before active => .face (before.precompose change) (fun point => active (change.apply point))

/-- The actual chosen value at a term component is transported over
the read prefix, then paired at that prefix. -/
private def packTerm {source target : Presheaf.{0}} {type : Fibrant.{0,0} target} {before : Map source target}
    (field : TermField type before) {d : Nat} (point : source.At d)
    (pref : CertifiedEnv (before.apply point)) (value : CertifiedEnv (field.member.apply point)) :
    CertifiedEnv (field.member.apply point) :=
  let index := (congrArg (fun result : type.family.total.At d => result.1) value.property).trans
    ((field.indexed point).trans pref.property.symm)
  ⟨⟨pref.val, cast (congrArg type.family.fibre index) value.val.2⟩, by
    obtain ⟨_, rfl⟩ := value
    apply Sigma.ext ((pref.property).trans (field.indexed point).symm)
    have typed {first next : target.At d} (same : first = next) (value : type.family.fibre first) :
        HEq (cast (congrArg type.family.fibre same) value) value := by
      subst next
      rfl
    exact typed index (field.member.apply point).2⟩

/-- Apply a substitution by evaluating its typed prefixes. Dimension
and face fields share the same exact environment certificate. -/
def compileAt {source : Presheaf.{0}} :
    {target : Presheaf.{0}} → {count : Nat} → {telescope : Telescope target count} →
    {map : Map source target} → Code source telescope map → (point : source.At d) →
    ReadyCuts.Rooted (CertifiedEnv (map.apply point))
  | _, _, _, _, .parameters map, point => .atom ⟨map.apply point, rfl⟩
  | _, _, _, _, .term before field, point =>
    (before.compileAt point).map₂ (.atom ⟨field.member.apply point, rfl⟩) (packTerm field point)
  | _, _, _, _, .dimension before coordinate, point =>
    (before.compileAt point).map₂ (.atom (⟨coordinate.apply point, rfl⟩ : CertifiedEnv (coordinate.apply point)))
      (fun pref arg => ⟨(pref.val, arg.val), Prod.ext pref.property arg.property⟩)
  | _, _, _, _, .face before active, point =>
    (before.compileAt point).map fun pref => ⟨⟨pref.val, pref.property.symm ▸ active point⟩, Subtype.ext pref.property⟩

theorem compileAt_terminal {source target : Presheaf.{0}} {telescope : Telescope target count}
    {map : Map source target} (code : Code source telescope map) (point : source.At d)
    {state : ReadyCuts.State (code.compileAt point).program}
    (reachable : ReadyCuts.Reaches (ReadyCuts.initial (code.compileAt point).program) state)
    (terminal : ReadyCuts.Terminal state) :
    (((state.values (code.compileAt point).root).map (cast (code.compileAt point).resultType)).map Subtype.val) =
      some (map.apply point) :=
  (congrArg (Option.map Subtype.val) ((code.compileAt point).terminal_value reachable terminal)).trans
    (congrArg some (code.compileAt point).canonical.property)

theorem compileAt_restrict {source target : Presheaf.{0}} {telescope : Telescope target count}
    {map : Map source target} (code : Code source telescope map) (point : source.At d) (sub : CubeSub d e) :
    target.restrict (code.compileAt point).canonical.val sub =
      (code.compileAt (source.restrict point sub)).canonical.val :=
  (congrArg (fun actual => target.restrict actual sub) (code.compileAt point).canonical.property).trans
    ((map.natural point sub).trans (code.compileAt (source.restrict point sub)).canonical.property.symm)

theorem compileAt_precompose {source target new : Presheaf.{0}} {telescope : Telescope target count}
    {map : Map source target} (code : Code source telescope map) (change : Map new source) (point : new.At d) :
    ((code.precompose change).compileAt point).canonical.val = (code.compileAt (change.apply point)).canonical.val :=
  ((code.precompose change).compileAt point).canonical.property.trans
    (code.compileAt (change.apply point)).canonical.property.symm

private def lookupValue {source target : Presheaf.{0}} (map : Map source target)
    (field : Field target) (point : source.At d) (actual : CertifiedEnv (map.apply point)) :
    ((field.pull map).inContext.family.total.At d) :=
  let pulled := field.pull map
  (pulled.type.family.reindexLift pulled.parameter).lift point (field.member.apply actual.val)
    ((field.atParameter actual.val).trans (congrArg field.parameter.apply actual.property))

private theorem lookupValue_eq {source target : Presheaf.{0}} (map : Map source target)
    (field : Field target) (point : source.At d) (actual : CertifiedEnv (map.apply point)) :
    lookupValue map field point actual = (field.pull map).sectionMap.apply point := by
  obtain ⟨_, rfl⟩ := actual
  rfl

/-- Look up a variable in a substituted context. The graph first
reads the substituted environment and then lifts the projected member
to its dependent type over the source. -/
def compileLookup {source target : Presheaf.{0}} {map : Map source target}
    {telescope : Telescope target count} (code : Code source telescope map) (index : Fin count)
    (point : source.At d) :
    ReadyCuts.Rooted (((telescope.field index).pull map).inContext.family.total.At d) :=
  (code.compileAt point).map (lookupValue map (telescope.field index) point)

theorem compileLookup_canonical {source target : Presheaf.{0}} {map : Map source target}
    {telescope : Telescope target count} (code : Code source telescope map) (index : Fin count)
    (point : source.At d) :
    (code.compileLookup index point).canonical = ((telescope.field index).pull map).sectionMap.apply point := by
  exact (ReadyCuts.Rooted.canonical_map _ _).trans (lookupValue_eq map (telescope.field index) point _)

theorem compileLookup_restrict {source target : Presheaf.{0}} {map : Map source target}
    {telescope : Telescope target count} (code : Code source telescope map) (index : Fin count)
    (point : source.At d) (sub : CubeSub d e) :
    ((telescope.field index).pull map).inContext.family.total.restrict (code.compileLookup index point).canonical sub =
      (code.compileLookup index (source.restrict point sub)).canonical := by
  rw [compileLookup_canonical, compileLookup_canonical]
  exact ((telescope.field index).pull map).sectionMap_restrict point sub

def lookupTerm {source target : Presheaf.{0}} {map : Map source target} {telescope : Telescope target count}
    (code : Code source telescope map) (index : Fin count) (point : source.At d) :
    JudgementCompiler.Value ((telescope.field index).pull map).inContext.family.total
      (((telescope.field index).pull map).sectionMap.apply point) :=
  .ready ((code.compileLookup index point).certified.map fun value =>
    ⟨value.val, value.property.trans (code.compileLookup_canonical index point)⟩)

private def liftBody {source target : Presheaf.{0}} {map : Map source target}
    (type : Fibrant.{0,0} target) (point : source.At d) {chosen : type.family.total.At d}
    (typed : type.family.projection.apply chosen = map.apply point)
    (environment : CertifiedEnv (map.apply point)) (actual : JudgementCompiler.ValueAt chosen) :
    (type.reindex map).family.total.At d :=
  let atReadPrefix := (congrArg type.family.projection.apply actual.property).trans
    (typed.trans environment.property.symm)
  (type.family.reindexLift map).lift point actual.val (atReadPrefix.trans environment.property)

private theorem liftBody_eq {source target : Presheaf.{0}} {map : Map source target}
    (type : Fibrant.{0,0} target) (point : source.At d) {chosen : type.family.total.At d}
    (typed : type.family.projection.apply chosen = map.apply point)
    (environment : CertifiedEnv (map.apply point)) (actual : JudgementCompiler.ValueAt chosen) :
    liftBody type point typed environment actual = (type.family.reindexLift map).lift point chosen typed := by
  obtain ⟨_, rfl⟩ := actual
  rfl

/-- Compile a checked value at the substituted environment, and
recover it at the actual source index in the pulled-back type. -/
def compileBody {source target : Presheaf.{0}} {map : Map source target} {telescope : Telescope target count}
    (code : Code source telescope map) (type : Fibrant.{0,0} target) (point : source.At d)
    {chosen : type.family.total.At d} (body : JudgementCompiler.Value type.family.total chosen)
    (typed : type.family.projection.apply chosen = map.apply point) :
    ReadyCuts.Rooted ((type.reindex map).family.total.At d) :=
  (code.compileAt point).map₂ body.compile (liftBody type point typed)

theorem compileBody_canonical {source target : Presheaf.{0}} {map : Map source target} {telescope : Telescope target count}
    (code : Code source telescope map) (type : Fibrant.{0,0} target) (point : source.At d)
    {chosen : type.family.total.At d} (body : JudgementCompiler.Value type.family.total chosen)
    (typed : type.family.projection.apply chosen = map.apply point) :
    (code.compileBody type point body typed).canonical = (type.family.reindexLift map).lift point chosen typed :=
  (ReadyCuts.Rooted.canonical_map₂ _ _ _).trans (liftBody_eq type point typed _ _)

theorem compileBody_terminal {source target : Presheaf.{0}} {map : Map source target} {telescope : Telescope target count}
    (code : Code source telescope map) (type : Fibrant.{0,0} target) (point : source.At d)
    {chosen : type.family.total.At d} (body : JudgementCompiler.Value type.family.total chosen)
    (typed : type.family.projection.apply chosen = map.apply point)
    {state : ReadyCuts.State (code.compileBody type point body typed).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (code.compileBody type point body typed).program) state)
    (terminal : ReadyCuts.Terminal state) :
    let graph := code.compileBody type point body typed
    (state.values graph.root).map (cast graph.resultType) =
      some ((type.family.reindexLift map).lift point chosen typed) :=
  ((code.compileBody type point body typed).terminal_value reached terminal).trans
    (congrArg some (code.compileBody_canonical type point body typed))

end Code

section BinderLifts

variable {source target earlier : Presheaf.{0}}

def liftDimension (map : Map source target) : Map (intervalProduct source) (intervalProduct target) where
  apply value := (map.apply value.1, value.2)
  natural value sub := Prod.ext (map.natural value.1 sub) rfl

theorem liftDimension_identity (context : Presheaf.{0}) :
    liftDimension (Map.identityMap context) = Map.identityMap (intervalProduct context) :=
  Map.equal_of_apply_eq (fun _ => Prod.ext rfl rfl)

theorem liftDimension_then (first : Map source target) (next : Map target earlier) :
    (liftDimension first).thenMap (liftDimension next) = liftDimension (first.thenMap next) :=
  Map.equal_of_apply_eq (fun _ => rfl)

def liftFace (map : Map source target) (face : Face target) : Map (face.pull map).context face.context :=
  face.contextMap map

theorem liftFace_then (first : Map source target) (next : Map target earlier) (face : Face earlier) :
    (liftFace first (face.pull next)).thenMap (liftFace next face) = liftFace (first.thenMap next) face :=
  Map.equal_of_apply_eq (fun _ => Subtype.ext rfl)

def liftTerm (map : Map source target) (type : Fibrant.{0,0} target) :
    Map (type.reindex map).family.total type.family.total :=
  (type.family.reindexFamilyMap map).value

theorem liftTerm_projection (map : Map source target) (type : Fibrant.{0,0} target) :
    (liftTerm map type).thenMap type.family.projection = (type.reindex map).family.projection.thenMap map :=
  Map.equal_of_apply_eq (fun _ => rfl)

/-- The split reindexing equation identifies the chosen types. At each
argument, direct and successive lifts then have the same first and
second coordinates in the original total context. -/
theorem liftTerm_then_at (first : Map source target) (next : Map target earlier) (type : Fibrant.{0,0} earlier)
    (member : ((type.reindex next).reindex first).family.total.At d) :
    (liftTerm next type).apply ((liftTerm first (type.reindex next)).apply member) =
      (liftTerm (first.thenMap next) type).apply member := rfl

end BinderLifts

namespace Code

variable {source target : Presheaf.{0}} {map : Map source target} {telescope : Telescope target count}

def underDimension (substitution : Code source telescope map) :
    Code (intervalProduct source) (.dimension telescope) (liftDimension map) :=
  .dimension (substitution.precompose (ReflectedTelescope.forgetDimension source)) (dimComponent source)

def underFace (substitution : Code source telescope map) (guard : Face target) :
    Code (guard.pull map).context (.face telescope guard) (liftFace map guard) :=
  .face (substitution.precompose (ReflectedTelescope.forgetFace (guard.pull map))) (fun point => point.property)

def underTerm (substitution : Code source telescope map) (type : Fibrant.{0,0} target) :
    Code (type.reindex map).family.total (.term telescope type) (liftTerm map type) :=
  .term (substitution.precompose (type.reindex map).family.projection) ⟨liftTerm map type, fun _ => rfl⟩

theorem underTerm_latest {d : Nat} (substitution : Code source telescope map) (type : Fibrant.{0,0} target)
    (member : (type.reindex map).family.total.At d) :
    HEq (((substitution.underTerm type).compileLookup 0 member).canonical.2) member.2 := by
  rw [compileLookup_canonical]
  exact HEq.rfl

end Code

namespace Example

open PresheafNat (terminal naturals fibrantNat discreteMotive)

private def parent : Telescope fibrantNat.family.total 1 :=
  .term (.empty terminal) fibrantNat

private def number : Map fibrantNat.family.total naturals :=
  ⟨Sigma.snd, fun _ _ => rfl⟩

private def markedType : Fibrant.{0,0} fibrantNat.family.total :=
  (discreteMotive (fun n => Fin (n+1))).reindex number

private def targetTelescope : Telescope markedType.family.total 2 :=
  .term parent markedType

private def addMarkedValue : Map fibrantNat.family.total markedType.family.total where
  apply point := ⟨point, ⟨point.2, Nat.lt_succ_self _⟩⟩
  natural point sub := by
    apply Sigma.ext
    · rfl
    · exact HEq.rfl

private def substitution : Code fibrantNat.family.total targetTelescope addMarkedValue :=
  Code.factor targetTelescope addMarkedValue

private def point : fibrantNat.family.total.At 1 := ⟨(), (3 : Nat)⟩
private def newest : Fin 2 := 0

private def observe (member : ((targetTelescope.field newest).pull addMarkedValue).inContext.family.total.At 1) :
    Nat × Nat :=
  (Nat.succ member.1.2, member.2.val)

private def read : Nat × Nat := observe (substitution.compileLookup newest point).canonical

#guard read == (4, 3)

theorem lookup_terminal {state : ReadyCuts.State (substitution.compileLookup newest point).program}
    (reached : ReadyCuts.Reaches (ReadyCuts.initial (substitution.compileLookup newest point).program) state)
    (finished : ReadyCuts.Terminal state) :
    ((state.values (substitution.compileLookup newest point).root).map
      (cast (substitution.compileLookup newest point).resultType)).map observe = some (4, 3) := by
  apply (congrArg (Option.map observe) ((substitution.compileLookup newest point).terminal_value reached finished)).trans
  rw [Code.compileLookup_canonical]
  rfl

end Example

end NatCubical.Glue.Sections.MixedSubstitution
