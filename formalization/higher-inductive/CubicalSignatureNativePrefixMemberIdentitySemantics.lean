import CubicalSignatureNativePrefixRelativeIdentityRequests
import CubicalSignatureNativePrefixDisplayPresentation
import CubicalSignatureNativePrefixCodeDerivation
import CubicalSignatureKaposiKovacsDisplayedPathOverChange

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentitySemantics

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax (RawTerm Host Scope)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixComputedCodeIdentitySource (Action)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open CubicalMaps (Iso)
open BrownMappingPaths (paths endpoint applyPaths constant)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}

section Relative

variable {S E I : Shape P} {over : Morphism E I} (display : Presentation over)
  (index : Morphism S I) (ends : Bool → Morphism S E)
  (typed : ∀ side, (ends side).thenMap over = index)

private abbrev native (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E) := SignatureNativePrefixIdentityInputs.identityArity over index ends

abbrev relative (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)
    (typed : ∀ side, (ends side).thenMap over = index) := SignatureNativePrefixRelativeIdentityRequests.identity over index ends typed
abbrev parameter (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)
    (typed : ∀ side, (ends side).thenMap over = index) := SignatureNativePrefixRelativeIdentityRequests.parameter over index ends typed
abbrev whole (over : Morphism E I) (index : Morphism S I) (ends : Bool → Morphism S E)
    (typed : ∀ side, (ends side).thenMap over = index) := SignatureNativePrefixRelativeIdentityRequests.whole over index ends typed

/-- The constant index line and two actual sections of the represented
    display determine the homogeneous family at the selected index. -/
def line (X : C.Obj) : PathLine (S.space X) (display.family X).family.projection where
  line point := (I.space X).restrict ((index.map X).apply point) CubeSub.weaken
  natural point sub :=
    (restrict_weaken_lift (I.space X) ((index.map X).apply point) sub).trans
      (congrArg (fun value => (I.space X).restrict value CubeSub.weaken) ((index.map X).natural point sub))
  endpoint side := ((ends side).map X).thenMap (display.read X).backward
  endpoint_at side point :=
    (congrArg (fun map => map.apply (((ends side).map X).apply point)) (display.backward_over X)).trans
      ((congrArg (fun move : Morphism S I => (move.map X).apply point) (typed side)).trans
        (restrict_weaken_close (I.space X) ((index.map X).apply point) side).symm)

abbrev family (X : C.Obj) := SmallDisplayedPaths.fibrant (display.family X) (line display index ends typed X)

private def toWide (X : C.Obj) :
    Map ((native over index ends).space X) (line display index ends typed X).displayed.total where
  apply point :=
    let old := SignatureNativePrefixIdentityInputs.read over index ends point
    ⟨old.parameter, {
      value := (display.read X).backward.apply old.line
      atLine := (congrArg (fun map => map.apply old.line) (display.backward_over X)).trans old.projects
      endpoint side := ((display.read X).backward.natural old.line (CubeSub.close side)).trans
        (congrArg (display.read X).backward.apply (old.endpoint side)) }⟩
  natural point sub := by
    apply Sigma.ext
    · rfl
    apply PathLine.Member.heq_value rfl
    exact (display.read X).backward.natural
      (SignatureNativePrefixIdentityInputs.read over index ends point).line sub.lift

private def fromWide (X : C.Obj) :
    Map (line display index ends typed X).displayed.total ((native over index ends).space X) where
  apply point := SignatureNativePrefixIdentityInputs.write over index ends {
    parameter := point.1
    line := (display.read X).forward.apply point.2.value
    endpoint side := ((display.read X).forward.natural point.2.value (CubeSub.close side)).trans
      ((congrArg (display.read X).forward.apply (point.2.endpoint side)).trans
        ((display.read X).forward_backward (((ends side).map X).apply point.1)))
    projects := (congrArg (fun map => map.apply point.2.value) (display.over X)).trans point.2.atLine }
  natural point sub := Subtype.ext (Prod.ext rfl ((display.read X).forward.natural point.2.value sub.lift))

private theorem from_to (X : C.Obj) {d : Nat} (point : ((native over index ends).space X).At d) :
    (fromWide display index ends typed X).apply ((toWide display index ends typed X).apply point) = point :=
  Subtype.ext (Prod.ext rfl ((display.read X).forward_backward
    (SignatureNativePrefixIdentityInputs.read over index ends point).line))

private theorem to_from (X : C.Obj) {d : Nat} (point : (line display index ends typed X).displayed.total.At d) :
    (toWide display index ends typed X).apply ((fromWide display index ends typed X).apply point) = point :=
  Sigma.ext rfl (PathLine.Member.heq_value rfl ((display.read X).backward_forward point.2.value))

private def encode (X : C.Obj) := SmallDisplayedPaths.encodeMap (display.family X) (line display index ends typed X)
private def decode (X : C.Obj) := SmallDisplayedPaths.decodeMap (display.family X) (line display index ends typed X)

private def name (X : C.Obj) :
    Map ((relative over index ends typed).space X) (family display index ends typed X).family.total :=
  ((SignatureNativePrefixRelativeIdentityRequests.toNative over index ends typed).map X).thenMap
    ((toWide display index ends typed X).thenMap (decode display index ends typed X))

private def readback (X : C.Obj) :
    Map (family display index ends typed X).family.total ((relative over index ends typed).space X) :=
  ((encode display index ends typed X).thenMap (fromWide display index ends typed X)).thenMap
    ((SignatureNativePrefixRelativeIdentityRequests.into over index ends typed).map X)

private theorem encode_decode (X : C.Obj) {d : Nat}
    (point : (line display index ends typed X).displayed.total.At d) :
    (encode display index ends typed X).apply ((decode display index ends typed X).apply point) = point :=
  Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode point.2))

private theorem iso_left (X : C.Obj) {d : Nat} (point : ((relative over index ends typed).space X).At d) :
    (readback display index ends typed X).apply ((name display index ends typed X).apply point) = point := by
  let back := (SignatureNativePrefixRelativeIdentityRequests.toNative over index ends typed).map X
  let into := (SignatureNativePrefixRelativeIdentityRequests.into over index ends typed).map X
  let w := (toWide display index ends typed X).apply (back.apply point)
  exact (congrArg (fun value => into.apply ((fromWide display index ends typed X).apply value))
    (encode_decode display index ends typed X w)).trans
      ((congrArg into.apply (from_to display index ends typed X (back.apply point))).trans
        (congrArg (fun move : Morphism (relative over index ends typed) (relative over index ends typed) => (move.map X).apply point) (SignatureNativePrefixRelativeIdentityRequests.from_into over index ends typed)))

private theorem iso_right (X : C.Obj) {d : Nat} (point : (family display index ends typed X).family.total.At d) :
    (name display index ends typed X).apply ((readback display index ends typed X).apply point) = point := by
  let w := (encode display index ends typed X).apply point
  let nativePoint := (fromWide display index ends typed X).apply w
  let named := (toWide display index ends typed X).thenMap (decode display index ends typed X)
  exact (congrArg named.apply
    (congrArg (fun move : Morphism (native over index ends) (native over index ends) => (move.map X).apply nativePoint)
        (SignatureNativePrefixRelativeIdentityRequests.into_from over index ends typed))).trans
    ((congrArg (decode display index ends typed X).apply (to_from display index ends typed X w)).trans
      (Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode point.2))))

/-- The factorized request retains the original parameter and the whole
    proof, using the exact small path family and its native Kan choice. -/
def presentation : Presentation (parameter over index ends typed) where
  family := family display index ends typed
  read X := ⟨readback display index ends typed X, name display index ends typed X,
    iso_right display index ends typed X, iso_left display index ends typed X⟩
  over _ := Map.equal_of_apply_eq fun _ => rfl

/-- Interpreting path formation transports the original relative request's
    strict arrows, rather than selecting any new arrows for the path type. -/
abbrev interpreted : Endpoint S := (presentation display index ends typed).endpoint

abbrev proofLine (X : C.Obj) :
    Map (family display index ends typed X).family.total (paths (E.space X)) :=
  ((presentation display index ends typed).read X).forward.thenMap ((whole over index ends typed).map X)

theorem proofLine_restrict (X : C.Obj) {d e : Nat}
    (point : (family display index ends typed X).family.total.At d) (sub : CubeSub d e) :
    (E.space X).restrict ((proofLine display index ends typed X).apply point) sub.lift =
      (proofLine display index ends typed X).apply ((family display index ends typed X).family.total.restrict point sub) :=
  (proofLine display index ends typed X).natural point sub

theorem proofLine_end (X : C.Obj) (side : Bool) :
    (proofLine display index ends typed X).thenMap (endpoint (E.space X) side) =
      (family display index ends typed X).family.projection.thenMap ((ends side).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let request := (readback display index ends typed X).apply point
  exact congrArg (fun (value : (SignatureNativePrefixRelativeIdentityRequests.Requests over).space X |>.At d) =>
    value.val.1 (ULift.up side)) request.property

theorem proofLine_projects (X : C.Obj) :
    (proofLine display index ends typed X).thenMap (applyPaths (over.map X)) =
      ((family display index ends typed X).family.projection.thenMap (index.map X)).thenMap (constant (I.space X)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let request := (readback display index ends typed X).apply point
  exact congrArg (fun (value : (SignatureNativePrefixRelativeIdentityRequests.Requests over).space X |>.At d) =>
    value.val.2) request.property

theorem proofLine_change {X Y : C.Obj} (f : C.Hom X Y) :
    ((interpreted display index ends typed).change f).value.thenMap (proofLine display index ends typed Y) =
      (proofLine display index ends typed X).thenMap (applyPaths (E.change f)) := by
  apply Map.equal_of_apply_eq
  intro d point
  let represented := presentation display index ends typed
  let current := (represented.read X).forward.apply point
  let moved := ((relative over index ends typed).change f).apply current
  exact (congrArg ((whole over index ends typed).map Y).apply ((represented.read Y).forward_backward moved)).trans
    (congrArg (fun move => move.apply current) ((whole over index ends typed).natural f).symm)

/-- Reading the proof of a moving identity applies the old total motion
    and exchanges its two path axes, as prescribed by the actual request. -/
theorem proofLine_motion {X Y : C.Obj} (f : C.Hom X Y) :
    ((presentation display index ends typed).motions.value f).thenMap
      (applyPaths (proofLine display index ends typed Y)) =
    (proofLine display index ends typed (P f).apex).thenMap ((SignatureNativePrefixArityLimits.pathShape E).motion f) := by
  apply Map.equal_of_apply_eq
  intro d point
  let represented := presentation display index ends typed
  let current := (represented.read (P f).apex).forward.apply point
  let moved := ((relative over index ends typed).motion f).apply current
  exact (congrArg ((whole over index ends typed).map Y).apply ((represented.read Y).forward_backward moved)).trans
    (congrArg (fun move => move.apply current) ((whole over index ends typed).preserves f).symm)

variable {T : Shape P} (sub : Morphism T S)

include typed in
theorem reindexed_typed (side : Bool) :
    (sub.thenMap (ends side)).thenMap over = sub.thenMap index :=
  (Morphism.ext (funext fun _ => rfl)).trans
    (congrArg sub.thenMap (typed side))

/-- Substitution of the evaluated parameter preserves the exact chosen
    path family in every model, with both given sections pulled back. -/
theorem family_reindex (X : C.Obj) :
    (family display index ends typed X).reindex (sub.map X) =
      family display (sub.thenMap index) (fun side => sub.thenMap (ends side))
        (reindexed_typed index ends typed sub) X := by
  have pulled := StrictSmallDisplayedPaths.precompose_fibrant
    (display.family X) (line display index ends typed X) (sub.map X)
  exact pulled

end Relative

section Lexical

open SignatureSurface.Binding (memberMeaning)
open SignatureKaposiKovacsDisplayedPathOverChange
  (ambientMap ambient_value_at classify_decoded reindex_fibrant reindex_code)

variable {scope : Scope.{u}} {host : Host.{u}} {site : Site P scope} {written : RawTerm}
  (code : Meaning host site written) (motion : Motions code.endpoint)

abbrev evaluatedTotal := total code.endpoint motion
abbrev evaluatedProjection := projection code.endpoint motion

/-- Keep the earlier interpreted display unchanged, with its own total
    carrying the supplied whole motion. -/
def evaluated : Presentation (evaluatedProjection code motion) where
  family := code.endpoint.family
  read X := ⟨Map.identityMap (evaluatedTotal code motion |>.space X),
    Map.identityMap (evaluatedTotal code motion |>.space X), fun _ => rfl, fun _ => rfl⟩
  over _ := rfl

private abbrev originalFamily := Russell.decodeFibrant code.code.name

private theorem originalReindex (X : C.Obj) :
    (originalFamily code).reindex (site.chart X) = code.endpoint.family X :=
  Russell.decodeFibrant_reindex _ _

abbrev lexicalProjection (X : C.Obj) :=
  ambientMap (originalFamily code) (code.endpoint.family X) (site.chart X) (originalReindex code X)

/-- A selected term retains its actual native check, its concrete
    interpreted section and the exact decoded observation at the lexical site. -/
structure SelectedMember (source : RawTerm) where
  inferred : Value scope.total
  checked : RawTerm.elaborate host scope source = some inferred
  member : MemberAt code.code.name
  selected : host.atMember code.code inferred = some member
  value : Morphism site.input (evaluatedTotal code motion)
  sectionAt : value.thenMap (evaluatedProjection code motion) = Morphism.id site.input
  reads : ∀ X, (value.map X).thenMap (lexicalProjection code X).value =
    (site.chart X).thenMap member.term.name

/-- Equality of the universal decoded payload suffices for the exact
    lexical observation because both candidate values have the checked base. -/
theorem member_reads_of_payload (member : MemberAt code.code.name)
    (value : Morphism site.input (evaluatedTotal code motion))
    (sectionAt : value.thenMap (evaluatedProjection code motion) = Morphism.id site.input)
    (payload : ∀ X, (value.map X).thenMap (Russell.classifyTotal (code.endpoint.family X)).value =
      ((site.chart X).thenMap member.term.name).thenMap (Russell.decoded.reindexFamilyMap code.code.name).value) :
    ∀ X, (value.map X).thenMap (lexicalProjection code X).value = (site.chart X).thenMap member.term.name := by
  intro X
  apply Map.equal_of_apply_eq
  intro d point
  apply ambient_value_at (originalFamily code) (code.endpoint.family X) (site.chart X) (originalReindex code X)
  · exact (congrArg (site.chart X).apply
      (congrArg (fun move : Morphism site.input site.input => (move.map X).apply point) sectionAt)).trans
      (member.atParameter ((site.chart X).apply point)).symm
  · rw [classify_decoded]
    exact congrArg (fun move => move.apply point) (payload X)

variable {first last : RawTerm}
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)

def originalIdentity : MemberIdentity scope.total := memberMeaning a.member b.member

def sourceCode : Term scope.total russellUniverse.{u} := Term.named (originalIdentity code motion a b).code

/-- Replay the actual member-identity formation rule on its three proper
    children. The output is the identity code of the two selected members. -/
theorem source_checks : RawTerm.code host scope (.memberIdentity written first last) = some (sourceCode code motion a b) := by
  unfold RawTerm.code
  rw [RawTerm.elaborate, a.checked, b.checked]
  rw [show (RawTerm.elaborate host scope written).bind Host.asCode = some code.code from code.checked]
  simp only [Option.bind_eq_bind, Option.bind_some, a.selected, b.selected, Option.pure_def]
  rfl

def members : Bool → Morphism site.input (evaluatedTotal code motion)
  | false => a.value
  | true => b.value

theorem members_at (side : Bool) :
    (members code motion a b side).thenMap (evaluatedProjection code motion) = Morphism.id site.input := by
  cases side
  · exact a.sectionAt
  · exact b.sectionAt

abbrev evaluatedIdentity : Endpoint site.input :=
  interpreted (evaluated code motion) (Morphism.id site.input) (members code motion a b) (members_at code motion a b)

abbrev evaluatedProofLine (X : C.Obj) :=
  proofLine (evaluated code motion) (Morphism.id site.input) (members code motion a b) (members_at code motion a b) X

private theorem end_reads (X : C.Obj) {d : Nat} (point : (site.input.space X).At d) (side : Bool) :
    (lexicalProjection code X).value.apply
      (((line (evaluated code motion) (Morphism.id site.input) (members code motion a b) (members_at code motion a b)
        X).endpoint side).apply point) =
      ((originalIdentity code motion a b).line.endpoint side).apply ((site.chart X).apply point) := by
  cases side
  · exact congrArg (fun move => move.apply point) (a.reads X)
  · exact congrArg (fun move => move.apply point) (b.reads X)

/-- The independently interpreted family of complete relative proofs is
    the actual lexical decoder at every model, including the chosen Kan operations. -/
theorem evaluatedIdentity_family (X : C.Obj) :
    (evaluatedIdentity code motion a b).family X =
      Russell.decodeFibrant ((site.chart X).thenMap (sourceCode code motion a b).name) := by
  let identity := originalIdentity code motion a b
  have lexical := reindex_fibrant (originalFamily code) (code.endpoint.family X) identity.line
    (line (evaluated code motion) (Morphism.id site.input) (members code motion a b) (members_at code motion a b) X)
    (site.chart X) (site.chart X) (originalReindex code X)
    (fun point => ((site.chart X).natural point CubeSub.weaken).symm) (end_reads code motion a b X)
  exact lexical.symm.trans ((congrArg (fun fibrant => fibrant.reindex (site.chart X)) identity.code_decodes).symm.trans
    (Russell.decodeFibrant_reindex _ _))

private theorem identity_names (X : C.Obj) :
    ((evaluatedIdentity code motion a b).family X).classify = (site.chart X).thenMap (sourceCode code motion a b).name :=
  (congrArg Fibrant.classify (evaluatedIdentity_family code motion a b X)).trans (Russell.classify_decodeFibrant _)

/-- The member-identity leaf is a recursively reusable interpreted code.
    The underlying action comes from the relative request, not a code callback. -/
def meaning : Meaning host site (.memberIdentity written first last) :=
  ⟨sourceCode code motion a b, source_checks code motion a b,
    Action.ofEndpoint site (evaluatedIdentity code motion a b) (identity_names code motion a b)⟩

theorem meaning_endpoint :
    (meaning code motion a b).endpoint = evaluatedIdentity code motion a b :=
  Action.ofEndpoint_exact site (evaluatedIdentity code motion a b) (identity_names code motion a b)

section Proof

private abbrev proofDecoder := Russell.decodeFibrant (sourceCode code motion a b).name

private theorem proofReindex (X : C.Obj) :
    (proofDecoder code motion a b).reindex (site.chart X) = (evaluatedIdentity code motion a b).family X :=
  (Russell.decodeFibrant_reindex _ _).trans (evaluatedIdentity_family code motion a b X).symm

abbrev lexicalProofProjection (X : C.Obj) :=
  ambientMap (proofDecoder code motion a b) ((evaluatedIdentity code motion a b).family X)
    (site.chart X) (proofReindex code motion a b X)

private abbrev proofLift (X : C.Obj) :=
  SignatureKaposiKovacsDisplayedPathOverChange.ambientLift (proofDecoder code motion a b)
    ((evaluatedIdentity code motion a b).family X) (site.chart X) (proofReindex code motion a b X)

/-- A selected proof stores the real lexical conversion to the code
    produced by formation, independently of any evaluated proof value. -/
structure SelectedProof (source : RawTerm) where
  inferred : Value scope.total
  checked : RawTerm.elaborate host scope source = some inferred
  member : MemberAt (sourceCode code motion a b).name
  selected : host.atMember (sourceCode code motion a b) inferred = some member

variable {source : RawTerm} (proof : SelectedProof code motion a b source) (X : C.Obj)

private def proofValue {d : Nat} (point : (site.input.space X).At d) :
    ((evaluatedIdentity code motion a b).family X).family.total.At d :=
  (proofLift code motion a b X).lift point (proof.member.term.name.apply ((site.chart X).apply point))
    (proof.member.atParameter ((site.chart X).apply point))

/-- A checked raw proof is read in the native relative request by the
    actual cartesian lift of its selected compact member. -/
def realizeProof : Map (site.input.space X) ((evaluatedIdentity code motion a b).family X).family.total where
  apply point := proofValue code motion a b proof X point
  natural point sub := by
    let l := proofLift code motion a b X
    let into := (lexicalProofProjection code motion a b X).value
    let checked := proof.member.term.name
    let chart := site.chart X
    let source := (evaluatedIdentity code motion a b).family X
    let value := proofValue code motion a b proof X point
    apply l.ext
    · exact ((source.family.projection.natural value sub).symm.trans
        (congrArg (fun base => (site.input.space X).restrict base sub) (l.lift_parameter _ _ _))).trans
        (l.lift_parameter _ _ _).symm
    · exact ((into.natural value sub).symm.trans
        (congrArg (fun old => (proofDecoder code motion a b).family.total.restrict old sub)
          (l.lift_value _ _ _))).trans
        ((checked.natural (chart.apply point) sub).trans
          ((congrArg checked.apply (chart.natural point sub)).trans (l.lift_value _ _ _).symm))

theorem realizeProof_parameter :
    (realizeProof code motion a b proof X).thenMap ((evaluatedIdentity code motion a b).family X).family.projection =
      Map.identityMap (site.input.space X) :=
  Map.equal_of_apply_eq fun _ => (proofLift code motion a b X).lift_parameter _ _ _

theorem realizeProof_lexical :
    (realizeProof code motion a b proof X).thenMap (lexicalProofProjection code motion a b X).value =
      (site.chart X).thenMap proof.member.term.name :=
  Map.equal_of_apply_eq fun _ => (proofLift code motion a b X).lift_value _ _ _

abbrev realizedWhole := (realizeProof code motion a b proof X).thenMap (evaluatedProofLine code motion a b X)

theorem realizedWhole_end (side : Bool) :
    (realizedWhole code motion a b proof X).thenMap (endpoint (evaluatedTotal code motion |>.space X) side) =
      ((members code motion a b side).map X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let actual := realizeProof code motion a b proof X
  let form := evaluated code motion
  let index := Morphism.id site.input
  let ends := members code motion a b
  let typed := members_at code motion a b
  exact (congrArg (fun map => map.apply (actual.apply point)) (proofLine_end form index ends typed X side)).trans
    (congrArg ((ends side).map X).apply
      (congrArg (fun map => map.apply point) (realizeProof_parameter code motion a b proof X)))

theorem realizedWhole_projects :
    (realizedWhole code motion a b proof X).thenMap (applyPaths ((evaluatedProjection code motion).map X)) =
      constant (site.input.space X) := by
  apply Map.equal_of_apply_eq
  intro d point
  let actual := realizeProof code motion a b proof X
  let form := evaluated code motion
  let index := Morphism.id site.input
  let ends := members code motion a b
  let typed := members_at code motion a b
  exact (congrArg (fun map => map.apply (actual.apply point)) (proofLine_projects form index ends typed X)).trans
    (congrArg (constant (site.input.space X)).apply
      (congrArg (fun map => map.apply point) (realizeProof_parameter code motion a b proof X)))

end Proof
end Lexical

section CodeLeaf

variable {prior : SignatureNativeMixedPrefixes.Prefix B} {scope : Scope.{u}}
  {host : Host.{u}} {site : Site prior.paths scope} {written first last : RawTerm}
  (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)

def derivation : CodeDerivation host site (.memberIdentity written first last) :=
  .known (meaning code motion a b)

end CodeLeaf

end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentitySemantics
