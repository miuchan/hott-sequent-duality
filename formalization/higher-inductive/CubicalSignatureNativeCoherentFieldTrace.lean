import CubicalSignatureNativeAlgebraFieldMaps
import CubicalSignatureCodeIdentityMapCubes

namespace NatCubical.Glue.Sections.SignatureNativeCoherentFieldTrace

open SignatureIdentityCompiler (Context)
open SignatureSurface (Term)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureKaposiKovacsBinding (Fields)
open SignatureKaposiKovacsDisplayedTelescope (basePrefix)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureMixedDependentChoices (OverMap split)
open SignatureNativeAlgebraMaps (UniverseField)
open SignatureNativeAlgebraFieldMaps (Anchor Environment CodeIdentityLaw codeSquare identityAt pointFibre UniverseMaps)
open SignatureCodeIdentityMapCubes (Square HomotopySquare nameZero readZero constantSquare)
open SignatureAlgebraMapCubes (constant atZero atZero_constant)

universe u

noncomputable section

variable {X Y : Context.{u}} {first next : Scope.{u}} {p : Map X first.total} {q : Map Y next.total}
  {change : Map X Y} {sourceHost targetHost : Host.{u}}

section Signed

variable {firstLow firstHigh : Term first.total russellUniverse.{u}}
  {nextLow nextHigh : Term next.total russellUniverse.{u}}
  (environment : Environment p q change)
  (source : Graph (.codeIdentity firstLow firstHigh) p)
  (target : Graph (.codeIdentity nextLow nextHigh) q)

/-- A code identity uses the original lexical reads for both signed
universes and the actual admitted maps stored at those positions. -/
structure CodeSite (source : Graph (.codeIdentity firstLow firstHigh) p)
    (target : Graph (.codeIdentity nextLow nextHigh) q) (lower upper : Nat) where
  low : Anchor p q change lower
  high : Anchor p q change upper
  lowFound : environment lower = some low
  highFound : environment upper = some high
  sourceLow : RawTerm.code sourceHost first (.variable lower) = some firstLow
  targetLow : RawTerm.code targetHost next (.variable lower) = some nextLow
  sourceHigh : RawTerm.code sourceHost first (.variable upper) = some firstHigh
  targetHigh : RawTerm.code targetHost next (.variable upper) = some nextHigh

namespace CodeSite

variable {environment source target} {lower upper : Nat}
  (site : CodeSite (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper)

def lowerMap : UniverseField.MapOver ((identityAt source).endpoint false) ((identityAt target).endpoint false) change :=
  pointFibre site.low site.sourceLow site.targetLow

def upperMap : UniverseField.MapOver ((identityAt source).endpoint true) ((identityAt target).endpoint true) change :=
  pointFibre site.high site.sourceHigh site.targetHigh

/-- A field may compare its transport by an actual relative homotopy.
The maps at its two endpoints are fixed by the checked prefix. -/
structure Accepted where
  square : HomotopySquare (identityAt source) (identityAt target) change
  lower_exact : square.lower = site.lowerMap
  upper_exact : square.upper = site.upperMap

namespace Accepted

variable {site} (accepted : site.Accepted)

def cube : Square (source := identityAt source) (target := identityAt target) change 0 :=
  nameZero accepted.square

theorem cube_lower : accepted.cube.lower = constant site.lowerMap :=
  congrArg constant accepted.lower_exact

theorem cube_upper : accepted.cube.upper = constant site.upperMap :=
  congrArg constant accepted.upper_exact

theorem cube_reads : readZero accepted.cube = accepted.square :=
  SignatureCodeIdentityMapCubes.read_name accepted.square

end Accepted

def ofCube (cube : Square (source := identityAt source) (target := identityAt target) change 0)
    (low : cube.lower = constant site.lowerMap) (high : cube.upper = constant site.upperMap) : site.Accepted :=
  ⟨readZero cube, (congrArg atZero low).trans (atZero_constant _),
    (congrArg atZero high).trans (atZero_constant _)⟩

theorem ofCube_exact (cube : Square (source := identityAt source) (target := identityAt target) change 0)
    (low : cube.lower = constant site.lowerMap) (high : cube.upper = constant site.upperMap) :
    (site.ofCube cube low high).cube = cube :=
  SignatureCodeIdentityMapCubes.name_read cube

def ofStrict (strict : CodeIdentityLaw source target site.low site.high
    site.sourceLow site.targetLow site.sourceHigh site.targetHigh) : site.Accepted :=
  site.ofCube (constantSquare (codeSquare source target site.low site.high
    site.sourceLow site.targetLow site.sourceHigh site.targetHigh strict)) rfl rfl

theorem ofStrict_cube (strict : CodeIdentityLaw source target site.low site.high
    site.sourceLow site.targetLow site.sourceHigh site.targetHigh) :
    (site.ofStrict strict).cube =
      constantSquare (codeSquare source target site.low site.high
        site.sourceLow site.targetLow site.sourceHigh site.targetHigh strict) :=
  site.ofCube_exact _ rfl rfl

end CodeSite

end Signed

section Steps

variable (environment : Environment p q change)

def Ordinary : RawType → Prop
  | .codeIdentity _ _ => False
  | _ => True

/-- Keep the ordinary strict field rules. At a code identity the
field rule records a relative homotopy with the actual signed maps. -/
inductive Step :
    (written : RawType) → {l : TypeForm first.total} → {r : TypeForm next.total} →
    Graph l p → Graph r q → Type (u+2) where
  | ordinary {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
      {source : Graph l p} {target : Graph r q} (ordinaryType : Ordinary written)
      (strict : SignatureNativeAlgebraFieldMaps.Step (sourceHost := sourceHost) (targetHost := targetHost)
        environment written source target) : Step written source target
  | codeIdentity {lower upper : Nat}
      {firstLow firstHigh : Term first.total russellUniverse.{u}} {nextLow nextHigh : Term next.total russellUniverse.{u}}
      {source : Graph (.codeIdentity firstLow firstHigh) p} {target : Graph (.codeIdentity nextLow nextHigh) q}
      (site : CodeSite (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper)
      (accepted : site.Accepted) : Step (.codeIdentity (.variable lower) (.variable upper)) source target

namespace Step

variable {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
  {source : Graph l p} {target : Graph r q}

def introduced (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target) :
    Option (Anchor (first := first.bind l) (next := next.bind r) source.lift target.lift change 0) := by
  cases step with
  | ordinary _ strict => exact strict.introduced environment
  | codeIdentity _ _ => exact none

def nextEnvironment (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target) :
    Environment (first := first.bind l) (next := next.bind r) source.lift target.lift change :=
  environment.extend source target (introduced environment step)

def ofStrict (strict : SignatureNativeAlgebraFieldMaps.Step (sourceHost := sourceHost) (targetHost := targetHost)
    environment written source target) :
    Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target := by
  cases strict with
  | «universe» fibres => exact .ordinary True.intro (.universe fibres)
  | point anchor found firstRead nextRead related => exact .ordinary True.intro (.point anchor found firstRead nextRead related)
  | identity anchor found firstRead nextRead related => exact .ordinary True.intro (.identity anchor found firstRead nextRead related)
  | @codeIdentity lower upper firstLow firstHigh nextLow nextHigh leftGraph rightGraph low high lowFound highFound sourceLow targetLow sourceHigh targetHigh related =>
    let site : CodeSite (sourceHost := sourceHost) (targetHost := targetHost) environment leftGraph rightGraph lower upper :=
      ⟨low, high, lowFound, highFound, sourceLow, targetLow, sourceHigh, targetHigh⟩
    exact .codeIdentity site (site.ofStrict related)

theorem nextEnvironment_ofStrict (strict : SignatureNativeAlgebraFieldMaps.Step (sourceHost := sourceHost)
    (targetHost := targetHost) environment written source target) :
    nextEnvironment environment (ofStrict environment strict) = strict.nextEnvironment environment := by
  cases strict <;> rfl

end Step

end Steps

section Telescopes

variable (sourceHost targetHost : Host.{u}) (change : Map X Y)

/-- A local rule runs at its independently checked native declarations
and the two actual graphs of the selected model substitutions. -/
abbrev Reader :=
  ∀ {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total},
    RawType.Derives sourceHost first written l → RawType.Derives targetHost next written r →
    ∀ {parameter : Map X first.total} {targetParameter : Map Y next.total}
      (environment : Environment parameter targetParameter change)
      (source : Graph l parameter) (target : Graph r targetParameter),
      Option (Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target)

variable (universes : UniverseMaps change)

def SelectedStep {first next : Scope.{u}} {written : RawType} {l : TypeForm first.total} {r : TypeForm next.total}
    {p : Map X first.total} {q : Map Y next.total} {environment : Environment p q change}
    {source : Graph l p} {target : Graph r q}
    (step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target) : Prop := by
  cases step with
  | ordinary _ strict => exact SignatureNativeAlgebraFieldMaps.SelectedStep sourceHost targetHost change universes strict
  | codeIdentity _ _ => exact True

def Reader.ofUniverses : Reader sourceHost targetHost change :=
  fun {_ _ _ _ _} _ _ {_ _} environment source target => by
    classical
    exact if supported : Nonempty {step : Step environment _ source target //
      SelectedStep sourceHost targetHost change universes step} then
      some (Classical.choice supported).val
    else none

theorem Reader.ofUniverses_iff {first next : Scope.{u}} {written : RawType}
    {l : TypeForm first.total} {r : TypeForm next.total}
    (sRead : RawType.Derives sourceHost first written l) (tRead : RawType.Derives targetHost next written r)
    {p : Map X first.total} {q : Map Y next.total} (environment : Environment p q change)
    (source : Graph l p) (target : Graph r q) :
    ((Reader.ofUniverses sourceHost targetHost change universes) sRead tRead environment source target).isSome ↔
      Nonempty {step : Step environment written source target // SelectedStep sourceHost targetHost change universes step} := by
  classical
  unfold Reader.ofUniverses
  split <;> simp_all

theorem Reader.ofUniverses_selected {first next : Scope.{u}} {written : RawType}
    {l : TypeForm first.total} {r : TypeForm next.total}
    (sRead : RawType.Derives sourceHost first written l) (tRead : RawType.Derives targetHost next written r)
    {p : Map X first.total} {q : Map Y next.total} (environment : Environment p q change)
    (source : Graph l p) (target : Graph r q)
    {step : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written source target}
    (found : (Reader.ofUniverses sourceHost targetHost change universes) sRead tRead environment source target = some step) :
    SelectedStep sourceHost targetHost change universes step := by
  classical
  unfold Reader.ofUniverses at found
  split at found
  · rename_i all
    cases (Option.some.inj found).symm
    exact (Classical.choice all).property
  · cases found

/-- The chosen prefix maps and their relative homotopy suffice for
the actual local code-identity reader. -/
theorem Reader.ofUniverses_codeIdentity {first next : Scope.{u}} {lower upper : Nat}
    {lLow lHigh : Term first.total russellUniverse.{u}} {rLow rHigh : Term next.total russellUniverse.{u}}
    (sRead : RawType.Derives sourceHost first (.codeIdentity (.variable lower) (.variable upper)) (.codeIdentity lLow lHigh))
    (tRead : RawType.Derives targetHost next (.codeIdentity (.variable lower) (.variable upper)) (.codeIdentity rLow rHigh))
    {p : Map X first.total} {q : Map Y next.total} {environment : Environment p q change}
    {source : Graph (.codeIdentity lLow lHigh) p} {target : Graph (.codeIdentity rLow rHigh) q}
    (site : CodeSite (sourceHost := sourceHost) (targetHost := targetHost) environment source target lower upper)
    (accepted : site.Accepted) :
    ((Reader.ofUniverses sourceHost targetHost change universes) sRead tRead environment source target).isSome :=
  (Reader.ofUniverses_iff sourceHost targetHost change universes sRead tRead environment source target).mpr
    ⟨⟨.codeIdentity site accepted, True.intro⟩⟩

def Reader.fromStrict (strict : SignatureNativeAlgebraFieldMaps.Reader sourceHost targetHost change) :
    Reader sourceHost targetHost change :=
  fun {_ _ _ _ _} sRead tRead {_ _} environment source target =>
    (strict sRead tRead environment source target).map (Step.ofStrict environment)

variable (reader : Reader sourceHost targetHost change)

set_option genSizeOf false in
/-- The two checked native telescopes are compared in lockstep. The
next lookup table is determined by the actual field morphism and graphs. -/
inductive Trace :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {parameter : Map X first.total} {targetParameter : Map Y next.total},
      OverMap (basePrefix sourceFields) parameter → OverMap (basePrefix targetFields) targetParameter →
      Environment parameter targetParameter change → Type (u+2) where
  | empty {first next : Scope.{u}} {p : Map X first.total} {q : Map Y next.total}
      (source : OverMap (Map.identityMap first.total) p) (target : OverMap (Map.identityMap next.total) q)
      (environment : Environment p q change) :
      Trace (.empty first) (.empty next) source target environment
  | extend {first next : Scope.{u}} {written : RawType} {rest : RawSignature}
      {l : TypeForm first.total} {r : TypeForm next.total}
      {sourceRead : RawType.Derives sourceHost first written l}
      {targetRead : RawType.Derives targetHost next written r}
      {sourceFields : Fields sourceHost (first.bind l) rest} {targetFields : Fields targetHost (next.bind r) rest}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix (.extend l sourceRead sourceFields)) p}
      {target : OverMap (basePrefix (.extend r targetRead targetFields)) q}
      {environment : Environment p q change}
      (morphism : Step (sourceHost := sourceHost) (targetHost := targetHost) environment written
        (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1)
      (selected : reader sourceRead targetRead environment
        (split (basePrefix sourceFields) source).1 (split (basePrefix targetFields) target).1 = some morphism)
      (tail : Trace sourceFields targetFields
        (split (basePrefix sourceFields) source).2 (split (basePrefix targetFields) target).2
        (Step.nextEnvironment environment morphism)) :
      Trace (.extend l sourceRead sourceFields) (.extend r targetRead targetFields) source target environment

/-- Run the local readers at the exact restrictions of the original
two model substitutions, then recurse in the actual bound scopes. -/
def compile :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      (sourceFields : Fields sourceHost first written) (targetFields : Fields targetHost next written)
      {parameter : Map X first.total} {targetParameter : Map Y next.total}
      (source : OverMap (basePrefix sourceFields) parameter) (target : OverMap (basePrefix targetFields) targetParameter)
      (environment : Environment parameter targetParameter change),
      Option (Trace sourceHost targetHost change reader sourceFields targetFields source target environment)
  | _, _, _, .empty _, .empty _, _, _, source, target, environment =>
      some (.empty source target environment)
  | _, _, _, .extend _ sourceRead sourceFields, .extend _ targetRead targetFields, _, _, source, target, environment =>
      let left := split (basePrefix sourceFields) source
      let right := split (basePrefix targetFields) target
      (reader sourceRead targetRead environment left.1 right.1).attach.bind fun selected =>
        (compile sourceFields targetFields left.2 right.2 (Step.nextEnvironment environment selected.val)).map
          (.extend selected.val selected.property)
termination_by structural _ _ _ sourceFields _ _ _ _ _ _ => sourceFields

variable {first next : Scope.{u}} {written : RawSignature}
  {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
  {parameter : Map X first.total} {targetParameter : Map Y next.total}
  {source : OverMap (basePrefix sourceFields) parameter} {target : OverMap (basePrefix targetFields) targetParameter}
  {environment : Environment parameter targetParameter change}
  (checked : Trace sourceHost targetHost change reader sourceFields targetFields source target environment)

theorem compile_replays :
    compile sourceHost targetHost change reader sourceFields targetFields source target environment = some checked := by
  induction checked with
  | empty => rfl
  | extend head selected tail induction =>
    rw [compile, Option.attach_eq_some _ ⟨head, selected⟩, Option.bind_some, induction, Option.map_some]

/-- The exact compiler replay accompanies both original signature checks. -/
theorem accepted_checks :
    compile sourceHost targetHost change reader sourceFields targetFields source target environment = some checked ∧
      SignatureKaposiKovacsSyntax.checkSignature sourceHost first written = some sourceFields.finish ∧
      SignatureKaposiKovacsSyntax.checkSignature targetHost next written = some targetFields.finish :=
  ⟨compile_replays sourceHost targetHost change reader checked, sourceFields.checks, targetFields.checks⟩

variable {sourceHost targetHost change reader} in
def Trace.finalEnvironment :
    ∀ {first next : Scope.{u}} {written : RawSignature}
      {sourceFields : Fields sourceHost first written} {targetFields : Fields targetHost next written}
      {p : Map X first.total} {q : Map Y next.total}
      {source : OverMap (basePrefix sourceFields) p} {target : OverMap (basePrefix targetFields) q}
      {environment : Environment p q change},
    Trace sourceHost targetHost change reader sourceFields targetFields source target environment →
      Environment (first := sourceFields.finish) (next := targetFields.finish) source.val target.val change
  | first, next, _, _, _, p, q, _, _, _, .empty source target environment =>
    let left : source.val = p := source.property
    let right : target.val = q := target.property
    cast (congrArg (fun name => Environment (first := first) (next := next) name target.val change) left.symm)
      (cast (congrArg (fun name => Environment (first := first) (next := next) p name change) right.symm) environment)
  | _, _, _, _, _, _, _, _, _, _, .extend (sourceFields := left) (targetFields := right) _ _ tail =>
    @finalEnvironment _ _ _ left right _ _ _ _ _ tail

private theorem retag_at {L R : Scope.{u}} {p pp : Map X L.total} {q qq : Map Y R.total}
    (left : p = pp) (right : q = qq) (entries : Environment p q change) {index : Nat}
    (anchor : Anchor p q change index) (located : entries index = some anchor) :
    let moved := cast (congrArg (fun name => Environment (first := L) (next := R) name qq change) left)
      (cast (congrArg (fun name => Environment (first := L) (next := R) p name change) right) entries)
    ∃ chosen, moved index = some chosen ∧ chosen.interpretation = anchor.interpretation := by
  cases left
  cases right
  exact ⟨anchor, located, rfl⟩

/-- Every earlier anchor survives the complete recursive map, at its
original de Bruijn index shifted by precisely the checked suffix. -/
theorem Trace.retains {index : Nat} (anchor : Anchor parameter targetParameter change index)
    (found : environment index = some anchor) :
    ∃ chosen, checked.finalEnvironment (index + written.length) = some chosen ∧
      chosen.interpretation = anchor.interpretation := by
  induction checked generalizing index with
  | @empty first next p q source target environment =>
    have left : p = source.val := source.property.symm
    have right : q = target.val := target.property.symm
    simp only [Trace.finalEnvironment, List.length_nil, Nat.add_zero]
    exact retag_at change left right environment anchor found
  | @extend first next written rest l r sourceRead targetRead sourceFields targetFields p q source target environment morphism selected tail induction =>
    let left := (split (basePrefix sourceFields) source).1
    let right := (split (basePrefix targetFields) target).1
    have moved : (Step.nextEnvironment environment morphism) (index + 1) = some (anchor.weaken left right) :=
      Environment.extend_previous environment left right (Step.introduced environment morphism) index anchor found
    have offset : index + 1 + rest.length = index + (written :: rest).length := by
      simp only [List.length_cons]
      omega
    have kept := induction (anchor.weaken left right) moved
    simp only [Trace.finalEnvironment]
    rw [← offset]
    exact kept

/-- The original strict compiler trace maps to a coherent trace at the
same native declarations and chart substitutions. -/
def Trace.ofStrict (strictReader : SignatureNativeAlgebraFieldMaps.Reader sourceHost targetHost change)
    (strict : SignatureNativeAlgebraFieldMaps.Trace sourceHost targetHost change strictReader
      sourceFields targetFields source target environment) :
    Trace sourceHost targetHost change (Reader.fromStrict sourceHost targetHost change strictReader)
      sourceFields targetFields source target environment := by
  clear checked
  induction strict with
  | empty source target environment => exact .empty source target environment
  | extend morphism selected tail induction =>
    refine .extend (Step.ofStrict _ morphism) ?_ ?_
    · exact congrArg (Option.map (Step.ofStrict _)) selected
    · rw [Step.nextEnvironment_ofStrict]
      exact induction

end Telescopes

end
end NatCubical.Glue.Sections.SignatureNativeCoherentFieldTrace
