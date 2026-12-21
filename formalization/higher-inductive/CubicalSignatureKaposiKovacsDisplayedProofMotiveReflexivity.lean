import CubicalSignatureKaposiKovacsDisplayedProofMotiveNative

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (MemberAt SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember identity)
open SignatureKaposiKovacsDisplayedDerivedJ (binder)
open SignatureKaposiKovacsDisplayedRules (memberProof)
open SignatureKaposiKovacsDisplayedProofMotiveNative (pulledNativeProof specializedProof ProofValueCompatibility
  proof_value_of_decoding_square)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)

abbrev reflexiveIdentity := identity domain point point

abbrev openedIdentity := proofIdentity domain point

abbrev openedProjection := (binder domain point).forget

abbrev substituteReflexivity := (binder domain point).refl

theorem reflexive_ambient : (reflexiveIdentity domain point).ambient.reindex (openedProjection domain point) =
    (openedIdentity domain point).ambient :=
  (⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose _ _

theorem reflexive_parameter : (substituteReflexivity domain point).thenMap (openedProjection domain point) =
    Map.identityMap scope.total := Map.equal_of_apply_eq fun _ => rfl

/-- The original binder forgets exactly the underlying parameter of
the reflexive path. Its line and both endpoints specialize strictly. -/
theorem reflexive_line_at {d : Nat} (entry : scope.total.At d) :
    (openedProjection domain point).apply
      ((openedIdentity domain point).line.line ((substituteReflexivity domain point).apply entry)) =
      (reflexiveIdentity domain point).line.line entry :=
  ((openedProjection domain point).natural ((substituteReflexivity domain point).apply entry) CubeSub.weaken).symm

abbrev ambientProjection := (SignatureLexical.decodedMap (openedProjection domain point) domain.code.name).value

theorem reflexive_endpoint_at {d : Nat} (entry : scope.total.At d) (side : Bool) :
    (ambientProjection domain point).apply (((openedIdentity domain point).line.endpoint side).apply
      ((substituteReflexivity domain point).apply entry)) =
      ((reflexiveIdentity domain point).line.endpoint side).apply entry := by
  let forget := openedProjection domain point
  let opened := (substituteReflexivity domain point).apply entry
  cases side
  · exact SignatureLexical.member_reads forget domain.code.name (forget.thenMap point.member.term.name)
      (fun pointAt => point.member.atParameter (forget.apply pointAt)) opened
  · have raw := SignatureLexical.member_reads forget domain.code.name (binder domain point).endpoint
      (binder domain point).endpoint_over opened
    exact raw.trans ((binder domain point).refl_endpoint entry)

theorem reflexive_endpoint_map (side : Bool) :
    ((substituteReflexivity domain point).thenMap ((openedIdentity domain point).line.endpoint side)).thenMap
      (ambientProjection domain point) = (reflexiveIdentity domain point).line.endpoint side :=
  Map.equal_of_apply_eq fun entry => reflexive_endpoint_at domain point entry side

private theorem section_payload {A : Context.{u}} {first next : Fibrant.{u+1,u} A} (same : first = next)
    (value : SectionAt first) {d : Nat} (entry : A.At d) :
    HEq ((cast (congrArg SectionAt same) value).term.name.apply entry).2 (value.term.name.apply entry).2 := by
  cases same
  rfl

private theorem retag_member_payload {A : Context.{u}} {first next : Map A russellUniverse.{u}} (same : first = next)
    (value : MemberAt first) {d : Nat} (entry : A.At d) :
    HEq ((show MemberAt next from same ▸ value).term.name.apply entry).2 (value.term.name.apply entry).2 := by
  cases same
  rfl

private theorem realized_payload {X Y : Context.{u}} (projection : Map X Y) (code : Map Y russellUniverse.{u})
    {d : Nat} (entry : (Russell.decodeFibrant (projection.thenMap code)).family.total.At d) :
    HEq ((SignatureLexical.decodedMap projection code).value.apply entry).2 entry.2 := by
  let decoded : Fibrant.{u+1,u} russellUniverse.{u} := ⟨Russell.decoded, Russell.decodedKan⟩
  exact (Russell.decodeFibrant code).family.realizedMap_value projection
    (congrArg Fibrant.family (decoded.reindex_compose code projection)) entry

abbrev originalOpenedSection : SectionAt (openedIdentity domain point).family :=
  cast (congrArg SectionAt (openedIdentity domain point).code_decodes) (nativeProof domain point)

abbrev specializedSection (codeEquality : (substituteReflexivity domain point).thenMap (proofCode domain point) =
    (reflexiveIdentity domain point).code) : SectionAt (reflexiveIdentity domain point).family :=
  cast (congrArg SectionAt (reflexiveIdentity domain point).code_decodes) (specializedProof domain point codeEquality)

/-- Strict transport changes no compact proof payload. This keeps
the chosen proof through both original Russell decoding and the
ordinary lexical substitution. -/
theorem specialized_payload
    (codeEquality : (substituteReflexivity domain point).thenMap (proofCode domain point) =
      (reflexiveIdentity domain point).code) {d : Nat} (entry : scope.total.At d) :
    HEq ((specializedSection domain point codeEquality).term.name.apply entry).2
      ((originalOpenedSection domain point).term.name.apply ((substituteReflexivity domain point).apply entry)).2 := by
  let opened := openedIdentity domain point
  let target := reflexiveIdentity domain point
  let sub := substituteReflexivity domain point
  let supplied := nativeProof domain point
  let pulled := pulledNativeProof domain point
  let originalEntry := sub.apply entry
  have read := SignatureLexical.member_reads sub opened.code (sub.thenMap supplied.term.name)
    (fun entry => supplied.atParameter (sub.apply entry)) entry
  have payload : HEq (pulled.term.name.apply entry).2 (supplied.term.name.apply originalEntry).2 :=
    (realized_payload sub opened.code (pulled.term.name.apply entry)).symm.trans
      (Sigma.mk.inj read).2
  have transport : HEq ((specializedProof domain point codeEquality).term.name.apply entry).2 (pulled.term.name.apply entry).2 :=
    retag_member_payload codeEquality pulled entry
  exact (section_payload target.code_decodes (specializedProof domain point codeEquality) entry).trans
    (transport.trans
      (payload.trans (section_payload opened.code_decodes supplied originalEntry).symm))

private theorem ambient_specializes : (openedIdentity domain point).ambient.reindex (substituteReflexivity domain point) =
    (reflexiveIdentity domain point).ambient := by
  rw [← reflexive_ambient domain point,
    (reflexiveIdentity domain point).ambient.reindex_compose,
    reflexive_parameter domain point, (reflexiveIdentity domain point).ambient.reindex_identity]

private abbrev ambientAgreement := congrArg Fibrant.family (ambient_specializes domain point)

private abbrev liftToOpening := (openedIdentity domain point).ambient.family.realizedMap
  (substituteReflexivity domain point) (ambientAgreement domain point)

private theorem lift_to_opening_payload {d : Nat} (entry : (reflexiveIdentity domain point).ambient.family.total.At d) :
    HEq ((liftToOpening domain point).value.apply entry).2 entry.2 :=
  (openedIdentity domain point).ambient.family.realizedMap_value _ (ambientAgreement domain point) entry

private theorem lift_to_opening_inverse : (liftToOpening domain point).value.thenMap (ambientProjection domain point) =
    Map.identityMap (reflexiveIdentity domain point).ambient.family.total := by
  apply Map.equal_of_apply_eq
  intro d entry
  let forget := openedProjection domain point
  let into := liftToOpening domain point
  let back := SignatureLexical.decodedMap forget domain.code.name
  have base := (back.over (into.value.apply entry)).trans (congrArg forget.apply (into.over entry))
  exact Sigma.ext base ((realized_payload forget domain.code.name (into.value.apply entry)).trans
    (lift_to_opening_payload domain point entry))

private abbrev reflexiveShape := SignatureKaposiKovacsDisplayedRelativeIdentity.shape
  (substituteReflexivity domain point) (openedIdentity domain point).ambient (openedIdentity domain point).line (fun _ => rfl)

private abbrev liftedLine := (reflexiveShape domain point).path (liftToOpening domain point)
  ((openedIdentity domain point).ambient.family.realizedLift _ (ambientAgreement domain point))

private theorem line_ext {base A B : Context.{u}} {projection : Map A B} {left right : PathLine base projection}
    (line : ∀ {d : Nat} (entry : base.At d), left.line entry = right.line entry)
    (ends : ∀ side, left.endpoint side = right.endpoint side) : left = right := by
  cases left with
  | mk leftLine leftNatural leftEnds leftAt =>
    cases right with
    | mk rightLine rightNatural rightEnds rightAt =>
      have lineName : @leftLine = @rightLine := funext fun _ => funext fun entry => line entry
      have endName : leftEnds = rightEnds := funext ends
      cases lineName
      cases endName
      rfl

private theorem lifted_line_eq : liftedLine domain point = (reflexiveIdentity domain point).line := by
  refine line_ext (fun _ => rfl) ?_
  intro side
  apply Map.equal_of_apply_eq
  intro d entry
  let shape := reflexiveShape domain point
  let into := liftToOpening domain point
  let value := ((liftedLine domain point).endpoint side).apply entry
  have same := shape.endpoint_maps into ((openedIdentity domain point).ambient.family.realizedLift _ (ambientAgreement domain point)) side entry
  exact (congrArg (fun name => name.apply value) (lift_to_opening_inverse domain point)).symm.trans
    ((congrArg (ambientProjection domain point).apply same).trans (reflexive_endpoint_at domain point entry side))

/-- The classified proof at the two opened slots specializes exactly
to the code of the original reflexive proof. -/
theorem reflexive_compact : (openedIdentity domain point).family.reindex (substituteReflexivity domain point) =
    (reflexiveIdentity domain point).family :=
  (StrictSmallDisplayedPaths.reindex_named_fibrant (openedIdentity domain point).ambient (openedIdentity domain point).line
    (substituteReflexivity domain point) (substituteReflexivity domain point)
    (reflexiveShape domain point) (ambient_specializes domain point)).trans
    (congrArg (SmallDisplayedPaths.fibrant (reflexiveIdentity domain point).ambient) (lifted_line_eq domain point))

theorem native_reflexive_code : (substituteReflexivity domain point).thenMap (proofCode domain point) =
    (reflexiveIdentity domain point).code :=
  (StrictSmallDisplayedPaths.classify_change (openedIdentity domain point).family (substituteReflexivity domain point)).symm.trans
    (congrArg Fibrant.classify (reflexive_compact domain point))

private theorem reindex_comparison {A B C D : Context.{u}} (family : Fibrant.{u+1,u} A)
    (line : PathLine B family.family.projection) (change : Map C B) (ambient : Map D A)
    (shape : PathLine.LinePull line change ambient) {newFamily : Fibrant.{u+1,u} D}
    (aligned : family.reindex ambient = newFamily) :
    StrictSmallDisplayedPaths.Comparison family.family line newFamily.family
      (shape.path (family.family.realizedMap ambient (congrArg Fibrant.family aligned))
        (family.family.realizedLift ambient (congrArg Fibrant.family aligned))) change := by
  cases aligned
  exact StrictSmallDisplayedPaths.Comparison.ofLinePull ambient shape

private theorem proof_comparison : StrictSmallDisplayedPaths.Comparison
    (openedIdentity domain point).ambient.family (openedIdentity domain point).line
    (reflexiveIdentity domain point).ambient.family (reflexiveIdentity domain point).line
    (substituteReflexivity domain point) :=
  (lifted_line_eq domain point) ▸ reindex_comparison (openedIdentity domain point).ambient (openedIdentity domain point).line
    (substituteReflexivity domain point) (substituteReflexivity domain point) (reflexiveShape domain point)
    (ambient_specializes domain point)

private theorem at_payload {A : Type (u+1)} {P : A → Type u} {q r : A} (same : q = r) (value : P q) :
    HEq (show P r from same ▸ value) value := by
  cases same
  rfl

private theorem encode_at {A B : Context.{u}} {family : Fibrant.{u+1,u} A}
    (line : PathLine B family.family.projection) {d : Nat} {q r : B.At d}
    (same : q = r) (value : SmallDisplayedPaths.Member family line q) :
    (SmallDisplayedPaths.Member.encode (family := family) (show SmallDisplayedPaths.Member family line r from same ▸ value)).value =
      (SmallDisplayedPaths.Member.encode (family := family) value).value := by
  cases same
  rfl

/-- Read both native expressions after the same strict code transport.
The compatible subtypes compare their actual stored fibre values;
the complete decoded cubes agree, including the old parameter. -/
theorem native_reflexive_decoding
    (codeEquality : (substituteReflexivity domain point).thenMap (proofCode domain point) =
      (reflexiveIdentity domain point).code) {d : Nat} (entry : scope.total.At d) :
    ((memberProof (reflexiveIdentity domain point) (specializedProof domain point codeEquality)).apply entry).2.value =
      (ambientProjection domain point).apply (((memberProof (openedIdentity domain point) (nativeProof domain point)).apply
        ((substituteReflexivity domain point).apply entry)).2.value) := by
  let target := reflexiveIdentity domain point
  let opened := openedIdentity domain point
  let forget := openedProjection domain point
  let argument := (substituteReflexivity domain point).apply entry
  let original := originalOpenedSection domain point
  let specialized := specializedSection domain point codeEquality
  let rawBefore := (original.term.name.apply argument).2
  let rawAfter := (specialized.term.name.apply entry).2
  let before : SmallDisplayedPaths.Member opened.ambient opened.line argument := original.atParameter argument ▸ rawBefore
  let after : SmallDisplayedPaths.Member target.ambient target.line entry := specialized.atParameter entry ▸ rawAfter
  let full := (SmallDisplayedPaths.Member.encode (family := opened.ambient) before).value
  have stored := (proof_comparison domain point).values entry (before := before) (after := after)
    ((at_payload (original.atParameter argument) rawBefore).trans ((specialized_payload domain point codeEquality entry).symm.trans
      (at_payload (specialized.atParameter entry) rawAfter).symm))
  have base := (reflexive_line_at domain point entry).symm.trans
    ((SignatureLexical.decodedMap forget domain.code.name).over full).symm
  have read : (SmallDisplayedPaths.Member.encode (family := target.ambient) after).value = (ambientProjection domain point).apply full :=
    Sigma.ext base (stored.symm.trans (realized_payload forget domain.code.name full).symm)
  exact (encode_at target.line (specialized.atParameter entry) rawAfter).symm.trans
    (read.trans (congrArg (ambientProjection domain point).apply (encode_at opened.line (original.atParameter argument) rawBefore)))

theorem native_reflexive_proof : ProofValueCompatibility domain point :=
  proof_value_of_decoding_square domain point (native_reflexive_code domain point)
    (native_reflexive_decoding domain point (native_reflexive_code domain point))

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
