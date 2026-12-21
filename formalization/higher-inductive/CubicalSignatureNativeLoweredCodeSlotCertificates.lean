import CubicalSignatureNativeRetainedCodeLineCertificates

namespace NatCubical.Glue.Sections.SignatureNativeLoweredCodeSlotCertificates

open SignatureIdentityCompiler (Context)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Leaf Lowered)
open SignatureNativeMixedHeadInstallation (ancestor earlier bind)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineEndpointPaths (ExactPaths ready)
open SignatureNativePrefixEndpointTotals (Motions total)
open SignatureNativePrefixEndpointPathNames (Naming Request)
open SignatureNativePrefixEndpointPathNames (Request)
open SignatureNativePrefixCodeLineCertificates (synthesizePaths)
open SignatureNativePrefixDecodedDeclarationCertificates (Certificate synthesize)
open SignatureNativePrefixRestrictions (Restriction identity_motion)
open SignatureNativeRetainedWrittenBoundaries (endpoint motions)
open SignatureNativePointedRoofs (unitFamily)
open SignatureNativeRawCodeFrontend (Read CodeSlots)
open SignatureNativeCodeSlotResolver (underLowered)
open SignatureNativeRetainedCodeLineCertificates (SupportedRead SupportedSlots singleSlot singleton_lookup variableHead variableHead_present)

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

/- The terminal head of an opened product installs exactly one native
   extension. Its preceding objects, arrows and paths are read literally. -/
private def canonicalShape (leaf : Leaf host P recipe site) (input : Shape P.paths) : Shape leaf.next.paths :=
  match leaf with
  | .universe location => SignatureNativePrefixUniverseShapes.weaken location.input input
  | .decoded _ fields => SignatureNativePrefixExpressions.weaken fields.guard.rule fields.guard.evaluation input
  | .identity header data => SignatureNativePrefixComputedCodeIdentitySource.weaken site header data.lower data.upper
      (fun f => ready f data.paths) input
  | .namedIdentity _ _ =>
    { space X := input.space X.old
      change f := input.change f.native.old
      change_id X := input.change_id X.old
      change_comp f g := input.change_comp f.native.old g.native.old
      motion f := input.motion f.native.old
      motion_lower f := input.motion_lower f.native.old
      motion_upper f := input.motion_upper f.native.old
      motion_graph f := input.motion_graph f.native.old }

private theorem shape_ext {Q : Prefix B} {first last : Shape Q.paths}
    (spaces : first.space = last.space) (maps : HEq (@first.change) (@last.change))
    (paths : HEq (@first.motion) (@last.motion)) : first = last := by
  cases first
  cases last
  cases spaces
  cases maps
  cases paths
  rfl

private theorem identity_motion_twice {S : Shape P.paths} {X Y : P.models.Obj} (f : P.models.Hom X Y) :
    (S.change (P.models.thenDo (P.models.id (P.paths f).apex) (P.models.id (P.paths f).apex))).thenMap (S.motion f) = S.motion f :=
  (congrArg (fun arrow => (S.change arrow).thenMap (S.motion f)) (P.models.id_then _)).trans (identity_motion (S := S) f)

/-- The actual restriction used by the lowered reader inserts only
    identities at the original path apex. -/
private theorem canonical_shape (leaf : Leaf host P recipe site) (input : Shape P.paths) :
    (ancestor leaf).shape input = canonicalShape leaf input := by
  apply shape_ext (first := (ancestor leaf).shape input) (last := canonicalShape leaf input)
  · cases leaf <;> rfl
  · cases leaf <;> rfl
  cases leaf with
  | «universe» location =>
    apply heq_of_eq
    funext X Y f
    exact identity_motion_twice (S := input) f.old
  | decoded read fields =>
    apply heq_of_eq
    funext X Y f
    exact identity_motion_twice (S := input) f.old
  | identity header data | namedIdentity header data =>
    apply heq_of_eq
    funext X Y f
    exact identity_motion_twice (S := input) f.native.old

private def canonicalEndpoint (leaf : Leaf host P recipe site) {S : Shape P.paths} (entry : Endpoint S) :
    Endpoint (canonicalShape leaf S) :=
  match leaf with
  | .universe _ =>
    ⟨fun X => entry.family X.old, fun f => entry.change f.old, fun X => entry.map_id X.old,
      fun f g => entry.map_comp f.old g.old⟩
  | .decoded _ _ =>
    ⟨fun X => entry.family X.old, fun f => entry.change f.old, fun X => entry.map_id X.old,
      fun f g => entry.map_comp f.old g.old⟩
  | .identity _ _ | .namedIdentity _ _ =>
    ⟨fun X => entry.family X.old, fun f => entry.change f.native.old, fun X => entry.map_id X.old,
      fun f g => entry.map_comp f.native.old g.native.old⟩

private theorem endpoint_heq {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (atObjects : HEq first.family last.family)
    (atArrows : HEq (@first.change) (@last.change)) : HEq first last := by
  cases same
  cases first
  cases last
  cases atObjects
  cases atArrows
  rfl

private theorem canonical_endpoint (leaf : Leaf host P recipe site)
    {S : Shape P.paths} (entry : Endpoint S) : HEq (endpoint (ancestor leaf) entry) (canonicalEndpoint leaf entry) := by
  apply endpoint_heq (canonical_shape leaf S)
  · cases leaf <;> rfl
  · cases leaf <;> rfl

private def canonicalMotions (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S} (trajectory : Motions entry) :
    Motions (canonicalEndpoint leaf entry) :=
  match leaf with
  | .universe _ =>
    ⟨fun f => trajectory.value f.old, fun f => trajectory.projects f.old, fun f => trajectory.lower f.old,
      fun f => trajectory.upper f.old, fun f => trajectory.graph f.old⟩
  | .decoded _ _ =>
    ⟨fun f => trajectory.value f.old, fun f => trajectory.projects f.old, fun f => trajectory.lower f.old,
      fun f => trajectory.upper f.old, fun f => trajectory.graph f.old⟩
  | .identity _ _ | .namedIdentity _ _ =>
    ⟨fun f => trajectory.value f.native.old, fun f => trajectory.projects f.native.old, fun f => trajectory.lower f.native.old,
      fun f => trajectory.upper f.native.old, fun f => trajectory.graph f.native.old⟩

private theorem motions_heq {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (ends : HEq first last)
    {a : Motions first} {b : Motions last} (values : HEq (@a.value) (@b.value)) : HEq a b := by
  cases same
  cases ends
  cases a
  cases b
  cases values
  rfl

private theorem canonical_motions (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S} (trajectory : Motions entry) :
    HEq (motions (ancestor leaf) trajectory) (canonicalMotions leaf trajectory) := by
  apply motions_heq (canonical_shape leaf S) (canonical_endpoint leaf entry)
  cases leaf with
  | «universe» location =>
    apply heq_of_eq
    funext X Y f
    exact identity_motion_twice (S := total entry trajectory) f.old
  | decoded read fields =>
    apply heq_of_eq
    funext X Y f
    exact identity_motion_twice (S := total entry trajectory) f.old
  | identity header data | namedIdentity header data =>
    apply heq_of_eq
    funext X Y f
    exact identity_motion_twice (S := total entry trajectory) f.native.old

private theorem canonical_paths (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S}
    (paths : ExactPaths entry) : ExactPaths (canonicalEndpoint leaf entry) := by
  cases leaf with
  | «universe» location => exact ⟨fun f => paths.family f.old, fun f => paths.lower f.old,
      fun f => paths.upper f.old, fun f => paths.graph f.old⟩
  | decoded read fields => exact ⟨fun f => paths.family f.old, fun f => paths.lower f.old,
      fun f => paths.upper f.old, fun f => paths.graph f.old⟩
  | identity header data | namedIdentity header data => exact ⟨fun f => paths.family f.native.old, fun f => paths.lower f.native.old,
      fun f => paths.upper f.native.old, fun f => paths.graph f.native.old⟩

private theorem retagPaths {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (ends : HEq first last) (paths : ExactPaths last) : ExactPaths first := by
  cases same
  cases ends
  exact paths

/-- Old exact path evidence follows the entire lowered head through
    the actual terminal declaration, independently of the opened spine. -/
theorem ancestor_paths (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S}
    (paths : ExactPaths entry) : ExactPaths (endpoint (ancestor leaf) entry) :=
  retagPaths (canonical_shape leaf S) (canonical_endpoint leaf entry) (canonical_paths leaf paths)


private def earlierRequest (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S}
    {X Y : leaf.next.models.Obj} (f : leaf.next.models.Hom X Y) {A : Context.{u}}
    (request : Request (canonicalEndpoint leaf entry) f A) : Request entry ((ancestor leaf).functor.map f) A := by
  cases leaf <;> exact ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

private def canonicalNaming (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S}
    {motion : Motions entry} (named : Naming entry motion) : Naming (canonicalEndpoint leaf entry) (canonicalMotions leaf motion) where
  value {_ _} f {_} request := by
    let old := (ancestor leaf).functor.map f
    let earlier := earlierRequest leaf f request
    cases leaf <;> exact named.value old earlier
  atBase {_ _} f {_} request := by
    let old := (ancestor leaf).functor.map f
    let earlier := earlierRequest leaf f request
    cases leaf <;> exact named.atBase old earlier
  atCap {_ _} f {_} request := by
    let old := (ancestor leaf).functor.map f
    let earlier := earlierRequest leaf f request
    cases leaf <;> exact named.atCap old earlier
  atFull {_ _} f {_} request := by
    let old := (ancestor leaf).functor.map f
    let earlier := earlierRequest leaf f request
    cases leaf <;> exact named.atFull old earlier
  ext {_ _} f {_ _ _} base cap full := by
    let old := (ancestor leaf).functor.map f
    cases leaf <;> exact named.ext old base cap full

private def canonicalCertificate (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S}
    {motion : Motions entry} (known : Certificate (P := P) entry motion) :
    Certificate (P := leaf.next) (canonicalEndpoint leaf entry) (canonicalMotions leaf motion) where
  naming := canonicalNaming leaf known.naming
  support a b fib := by
    cases leaf with
    | «universe» location => exact known.support a.old b.old fib.1
    | decoded read fields => exact known.support a.old b.old fib
    | identity header data | namedIdentity header data => exact known.support a.native.old b.native.old fib.1
  terminal := by
    cases leaf with
    | «universe» _ | decoded _ _ | identity _ _ => exact known.terminal
    | namedIdentity _ data =>
      change entry.family data.terminal.terminal.obj.old = unitFamily (S.space data.terminal.terminal.obj.old)
      rw [data.terminal_old]
      exact known.terminal

private def retagCertificate {Q : Prefix B} {S T : Shape Q.paths} (same : S = T)
    {first : Endpoint S} {last : Endpoint T} (ends : HEq first last)
    {a : Motions first} {b : Motions last} (values : HEq a b)
    (known : Certificate (P := Q) last b) : Certificate (P := Q) first a := by
  cases same
  cases ends
  cases values
  exact known

/-- Keep the earlier complete path names, matching pullback cones, and
    terminal fibre along the literal ancestor of a lowered head. -/
def ancestor_certificate (leaf : Leaf host P recipe site) {S : Shape P.paths} {entry : Endpoint S}
    {motion : Motions entry} (known : Certificate (P := P) entry motion) :
    Certificate (P := leaf.next) (endpoint (ancestor leaf) entry) (motions (ancestor leaf) motion) :=
  retagCertificate (canonical_shape leaf S) (canonical_endpoint leaf entry) (canonical_motions leaf motion)
    (canonicalCertificate leaf known)


section Slots

variable (head : Lowered recipe site)

private def ancestorMeaning {slot : Nat} (value : Read host site (.variable slot)) :
    Meaning host (earlier head) (.variable slot) :=
  ⟨value.tree.evaluate.code, value.tree.checked, Action.ofEndpoint (earlier head)
    (endpoint (ancestor head.leaf) value.tree.evaluate.endpoint) (fun _ => Russell.classify_decodeFibrant _)⟩

private theorem ancestorMeaning_endpoint {slot : Nat} (value : Read host site (.variable slot)) :
    (ancestorMeaning head value).endpoint = endpoint (ancestor head.leaf) value.tree.evaluate.endpoint :=
  Action.ofEndpoint_exact (earlier head) (code := value.tree.evaluate.code)
    (endpoint (ancestor head.leaf) value.tree.evaluate.endpoint) (fun _ => Russell.classify_decodeFibrant _)

private theorem present (slot : Nat) (value : Read host site (.variable slot)) :
    ((underLowered head (singleSlot slot value)).variableAt (slot+1)).isSome = true := by
  simp only [underLowered, singleton_lookup, Option.map_some, Option.isSome_some]

/-- Probe the actual original shifted code table of a lowered binder. -/
def appended (slot : Nat) (value : Read host site (.variable slot)) : Read host (bind head) (.variable (slot+1)) :=
  ((underLowered head (singleSlot slot value)).variableAt (slot+1)).get (present head slot value)

theorem appended_reads (slots : CodeSlots host site) {slot : Nat} {value : Read host site (.variable slot)}
    (found : slots.variableAt slot = some value) :
    (underLowered head slots).variableAt (slot+1) = some (appended head slot value) := by
  simp only [appended, underLowered, found, singleton_lookup, Option.map_some, Option.get_some]

/-- The evidence belongs to the same actual successor read returned by
    the ordinary lowerer, including its original slot offset. -/
def appended_support {slot : Nat} (value : Read host site (.variable slot)) (known : SupportedRead value) :
    SupportedRead (appended head slot value) := by
  unfold appended
  simp only [underLowered, singleton_lookup, Option.map_some, Option.get_some]
  refine ⟨(ancestor_certificate head.leaf (synthesize value.tree value.leaves known.inputs)).changeEndpoint
    (ancestorMeaning_endpoint head value).symm, ?_⟩
  change ExactPaths (ancestorMeaning head value).endpoint
  exact (ancestorMeaning_endpoint head value).symm ▸ ancestor_paths head.leaf (synthesizePaths value.tree known.paths)

/-- Every certified old code survives any terminal declaration of the actual mixed binder spine. -/
def loweredSupport (slots : CodeSlots host site) (known : SupportedSlots slots) :
    SupportedSlots (underLowered head slots) where
  evidence {slot} {value} found := by
    cases slot with
    | zero => cases found
    | succ slot =>
      cases old : slots.variableAt slot with
      | none =>
        simp only [underLowered, old, Option.map_none] at found
        cases found
      | some previous =>
        have same := Option.some.inj (found.symm.trans (appended_reads head slots old))
        subst value
        exact appended_support head previous (known.evidence old)

/-- The original lowered successor accepts the following variable code
    line from its two actual shifted code slots. -/
theorem lowered_head {slots : CodeSlots host site} (known : SupportedSlots slots) {left right : Nat}
    {before : Read host site (.variable left)} {after : Read host site (.variable right)}
    (foundLeft : slots.variableAt left = some before) (foundRight : slots.variableAt right = some after) :
    (variableHead (underLowered head slots) (loweredSupport head slots known) (left+1) (right+1)).isSome := by
  rw [variableHead_present, appended_reads head slots foundLeft, appended_reads head slots foundRight]
  rfl

end Slots

end
end NatCubical.Glue.Sections.SignatureNativeLoweredCodeSlotCertificates
