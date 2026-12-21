import CubicalSignatureKaposiKovacsDisplayedLocalCodes
import CubicalSignatureKaposiKovacsDisplayedRelativeIdentity
import CubicalFibrantReindexIso
import CubicalSignatureKaposiKovacsDisplayedInfinitaryCodes

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentity

open SignatureIdentityCompiler (Context MemberIdentity)
open SignatureSurface (Term MemberAt)
open SignatureLexicalTypeClosure (Value)
open SignatureKaposiKovacsSyntax
open SignatureKaposiKovacsDisplayedLocalCodes (CodeWitness CheckedCode)
open SignatureKaposiKovacsDisplayedRules (Endpoints overLine displayedIdentity)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness abstractWitness_apply)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureKaposiKovacsDisplayedRelativeIdentity (relativePath proofProjection liftProof liftProof_exact endpoint_exact)
open BoundSides (CubeSub)

universe u v w

section CompactPaths

variable {A : Presheaf.{v}} {B : Presheaf.{w}} (family : Fibrant.{v,u} A)
  (path : PathLine B family.family.projection)

private def presentation : FamilyMap.Presentation path.displayed.projection
    (SmallDisplayedPaths.displayed family path).projection where
  encode := ⟨SmallDisplayedPaths.encodeMap family path, fun _ => rfl⟩
  decode := ⟨SmallDisplayedPaths.decodeMap family path, fun _ => rfl⟩
  decode_encode member := Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.decode_encode member.2))
  encode_decode member := Sigma.ext rfl (heq_of_eq (SmallDisplayedPaths.Member.encode_decode member.2))

/-- The small path stores the small fibre member. Encoding it restores
the entire original displayed cube and its selected Kan composition. -/
def compactIso : FibrantIso (SmallDisplayedPaths.fibrant family path) (path.fibrant family.kan) where
  forward := (presentation family path).encode
  backward := (presentation family path).decode
  backward_forward := (presentation family path).decode_encode
  forward_backward := (presentation family path).encode_decode
  forward_preserves := (presentation family path).encode_preserves _
  backward_preserves := (presentation family path).decode_preserves _

theorem compact_signed {d : Nat} (member : (SmallDisplayedPaths.fibrant family path).family.total.At d)
    (side : Bool) :
    family.family.total.restrict ((compactIso family path).forward.value.apply member).2.value (CubeSub.close side) =
      (path.endpoint side).apply member.1 :=
  SmallDisplayedPaths.Member.endpoint (family := family) member.2 side

private def compactLift : (compactIso family path).forward.Lift where
  lift _ value _ := (compactIso family path).backward.value.apply value
  lift_parameter _ value over := ((compactIso family path).backward.over value).trans over
  lift_value _ _ _ := (compactIso family path).forward_backward _
  ext {_ _ _} _ values :=
    ((compactIso family path).backward_forward _).symm.trans
      ((congrArg (compactIso family path).backward.value.apply values).trans ((compactIso family path).backward_forward _))

/-- Both presentations pull back with the same chosen Kan structure,
including when the source and target fibre universes differ. -/
def compactReindex {P : Presheaf} (change : Map P B) :
    FibrantIso ((SmallDisplayedPaths.fibrant family path).reindex change) ((path.fibrant family.kan).reindex change) :=
  let compact := SmallDisplayedPaths.fibrant family path
  let encode := (compactIso family path).forward
  Fibrant.reindexIso ((compact.family.reindexFamilyMap change).thenFamily encode)
    ((compact.family.reindexLift change).thenLift (compactLift family path))
    (FamilyMap.Preserves.thenFamily (compact.reindex_preserves change) (compactIso family path).forward_preserves)

theorem compactReindex_reads {P : Presheaf} (change : Map P B)
    {d : Nat} (input : ((SmallDisplayedPaths.fibrant family path).reindex change).family.total.At d) :
    (path.displayed.reindexFamilyMap change).value.apply
      ((compactReindex family path change).forward.value.apply input) =
    (compactIso family path).forward.value.apply
      (((SmallDisplayedPaths.fibrant family path).family.reindexFamilyMap change).value.apply input) :=
  let compact := SmallDisplayedPaths.fibrant family path
  let encode := (compactIso family path).forward
  Fibrant.reindexIso_forward_project ((compact.family.reindexFamilyMap change).thenFamily encode)
    ((compact.family.reindexLift change).thenLift (compactLift family path))
    (FamilyMap.Preserves.thenFamily (compact.reindex_preserves change) (compactIso family path).forward_preserves) input

end CompactPaths

section MemberOperands

variable {scope : Scope.{u}} {Δ : Context.{u}} (over : Map Δ scope.total)
  (code : Term scope.total russellUniverse.{u}) (witness : CodeWitness (over.thenMap code.name))

abbrev ambient := Russell.decodeFibrant code.name
abbrev relativeAmbient := (ambient code).reindex over

/-- Read a relative member as the original decoded element, still at
the exact signature code and displayed prefix parameter. -/
def readRelativeMember : Map (relativeAmbient over code).family.total Russell.decoded.{u}.total :=
  ((ambient code).family.reindexFamilyMap over).value.thenMap (Russell.decoded.reindexFamilyMap code.name).value

theorem readRelativeMember_parameter :
    (readRelativeMember over code).thenMap Russell.decoded.projection =
      (relativeAmbient over code).family.projection.thenMap (over.thenMap code.name) := rfl

/-- Evaluate the original chosen code predicate in the actual
displayed prefix, independently of the size of that prefix. -/
noncomputable def relativePredicate : Fibrant.{u+1,u} (relativeAmbient over code).family.total :=
  Russell.decodeFibrant (witness.apply (relativeAmbient over code).family.projection (readRelativeMember over code)
    (readRelativeMember_parameter over code))

/-- Pull an independently typed underlying member to the exact
displayed parameter context. -/
def memberInPrefix (member : MemberAt code.name) : Map Δ (relativeAmbient over code).family.total :=
  liftMap ((ambient code).family.reindexLift over) (Map.identityMap Δ) (over.thenMap member.term.name)
    (fun point => member.atParameter (over.apply point))

theorem memberInPrefix_parameter (member : MemberAt code.name) {d : Nat} (point : Δ.At d) :
    (relativeAmbient over code).family.projection.apply ((memberInPrefix over code member).apply point) = point :=
  ((ambient code).family.reindexLift over).lift_parameter point (member.term.name.apply (over.apply point))
    (member.atParameter (over.apply point))

theorem memberInPrefix_original (member : MemberAt code.name) {d : Nat} (point : Δ.At d) :
    ((ambient code).family.reindexFamilyMap over).value.apply ((memberInPrefix over code member).apply point) =
      member.term.name.apply (over.apply point) :=
  ((ambient code).family.reindexLift over).lift_value point (member.term.name.apply (over.apply point))
    (member.atParameter (over.apply point))

variable (host : Host.{u})

/-- Independently checked native argument and its actual displayed
member at the selected domain, with exact projection. -/
structure LiftedMember (written : RawTerm) where
  member : MemberAt code.name
  reads : (RawTerm.elaborate host scope written).bind (host.atMember code) = some member
  lift : Map Δ (relativePredicate over code witness).family.total
  projects : lift.thenMap (relativePredicate over code witness).family.projection = memberInPrefix over code member

end MemberOperands

section IdentityCode

variable {host : Host.{u}} {scope : Scope.{u}} {Δ : Context.{u}} {over : Map Δ scope.total}
  {source first next : RawTerm} (domain : CheckedCode host over source)
  (lower : LiftedMember over domain.code domain.witness host first)
  (upper : LiftedMember over domain.code domain.witness host next)

def identity : MemberIdentity scope.total := SignatureSurface.Binding.memberMeaning lower.member upper.member

noncomputable abbrev nativeCode := Term.named (identity domain lower upper).code

noncomputable abbrev relativeLine := relativePath over (identity domain lower upper).ambient (identity domain lower upper).line (fun _ => rfl)

noncomputable abbrev predicate := relativePredicate over domain.code domain.witness

private def underlyingEndpoint (side : Bool) : MemberAt domain.code.name :=
  if side then upper.member else lower.member

private theorem actual_end
    (side : Bool) : (relativeLine domain lower upper).endpoint side =
      memberInPrefix over domain.code (underlyingEndpoint domain lower upper side) := by
  apply Map.equal_of_apply_eq
  intro d point
  apply ((ambient domain.code).family.reindexLift over).ext
  · exact (((relativeLine domain lower upper).endpoint_at side point).trans
      (restrict_weaken_close Δ point side)).trans
      (memberInPrefix_parameter over domain.code (underlyingEndpoint domain lower upper side) point).symm
  · exact (endpoint_exact over (identity domain lower upper).ambient (identity domain lower upper).line
      (fun _ => rfl) side point).trans
      (((by cases side <;> rfl) :
        ((identity domain lower upper).line.endpoint side).apply (over.apply point) =
          (underlyingEndpoint domain lower upper side).term.name.apply (over.apply point)).trans
        (memberInPrefix_original over domain.code (underlyingEndpoint domain lower upper side) point).symm)

noncomputable def relativeEnds : Endpoints (relativeLine domain lower upper) (predicate domain) where
  lift
    | false => lower.lift
    | true => upper.lift
  projects side point := by
    cases side
    · exact congrArg (fun map => map.apply point) (lower.projects.trans (actual_end domain lower upper false).symm)
    · exact congrArg (fun map => map.apply point) (upper.projects.trans (actual_end domain lower upper true).symm)

private theorem decode_pull (code : Map scope.total russellUniverse.{u}) :
    Russell.decodeFibrant (over.thenMap code) = (Russell.decodeFibrant code).reindex over :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose code over).symm

noncomputable abbrev codeInPrefix := over.thenMap (nativeCode domain lower upper).name
noncomputable abbrev decodedProof := Russell.decodeFibrant (codeInPrefix domain lower upper)

private theorem proof_type :
    decodedProof domain lower upper = (identity domain lower upper).family.reindex over :=
  (decode_pull (over := over) (identity domain lower upper).code).trans
    (congrArg (fun family : Fibrant.{u+1,u} scope.total => family.reindex over) (identity domain lower upper).code_decodes)

private def totalCast {P : Context.{u}} {first next : Fibrant.{u+1,u} P} (same : first = next) :
    Map first.family.total next.family.total := same ▸ Map.identityMap first.family.total

private theorem totalCast_at {P : Context.{u}} {first next : Fibrant.{u+1,u} P} (same : first = next)
    {d : Nat} (point : first.family.total.At d) : ((totalCast same).apply point).1 = point.1 := by
  cases same
  rfl

/-- Recover the full native small identity proof from the actual
decoded code at the displayed parameter. -/
noncomputable def originalProof :
    Map (decodedProof domain lower upper).family.total (identity domain lower upper).line.displayed.total :=
  let actual := identity domain lower upper
  (totalCast (proof_type domain lower upper)).thenMap ((actual.family.family.reindexFamilyMap over).value.thenMap
    (SmallDisplayedPaths.encodeMap actual.ambient actual.line))

private theorem originalProof_parameter {d : Nat} (point : (decodedProof domain lower upper).family.total.At d) :
    ((originalProof domain lower upper).apply point).1 = over.apply point.1 :=
  congrArg over.apply (totalCast_at (proof_type domain lower upper) point)

/-- The proof is lifted with its previous displayed parameter, before
any displayed identity judgement is formed. -/
noncomputable def relativeProof :
    Map (decodedProof domain lower upper).family.total (relativeLine domain lower upper).displayed.total :=
  liftProof over (identity domain lower upper).ambient (identity domain lower upper).line (fun _ => rfl)
    (decodedProof domain lower upper).family.projection (originalProof domain lower upper)
    (originalProof_parameter domain lower upper)

theorem relativeProof_exact :
    (relativeProof domain lower upper).thenMap
      (proofProjection over (identity domain lower upper).ambient (identity domain lower upper).line (fun _ => rfl)).value =
        originalProof domain lower upper :=
  liftProof_exact over (identity domain lower upper).ambient (identity domain lower upper).line (fun _ => rfl)
    (decodedProof domain lower upper).family.projection (originalProof domain lower upper)
    (originalProof_parameter domain lower upper)

/-- The displayed identity remains in the same Russell universe. Only
the small member of the actual path-over is stored. -/
noncomputable def smallIdentityFamily : Fibrant.{u+1,u} (decodedProof domain lower upper).family.total :=
  (SmallDisplayedPaths.fibrant (predicate domain)
    (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper))).reindex
    (relativeProof domain lower upper)

noncomputable def largeIdentityFamily : Fibrant.{u+1,u+1} (decodedProof domain lower upper).family.total :=
  (displayedIdentity (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper)).reindex
    (relativeProof domain lower upper)

noncomputable def exactPresentation : FibrantIso (smallIdentityFamily domain lower upper) (largeIdentityFamily domain lower upper) :=
  compactReindex (predicate domain)
    (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper))
    (relativeProof domain lower upper)

theorem nativeIdentity_accepts :
    RawTerm.code host scope (.memberIdentity source first next) = some (nativeCode domain lower upper) := by
  have found : RawTerm.elaborate host scope (.memberIdentity source first next) =
      some (.core (.code (nativeCode domain lower upper))) :=
    (RawTerm.member_identity_iff host scope _ _ _ _).mpr
      ⟨domain.code, domain.checked, lower.member, upper.member, lower.reads, upper.reads, rfl⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, found, rfl⟩

/-- Construct a same-universe code witness directly for the written
member identity and validate the original source term. -/
noncomputable def memberIdentityChecked : CheckedCode host over (.memberIdentity source first next) :=
  ⟨nativeCode domain lower upper, nativeIdentity_accepts domain lower upper,
    abstractWitness (codeInPrefix domain lower upper) (smallIdentityFamily domain lower upper).classify⟩

/-- Encode a small displayed member as the old large path-over, with
the actual native proof as its parameter. -/
noncomputable def displayedProof :
    Map (smallIdentityFamily domain lower upper).family.total
      (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper)).displayed.total :=
  let path := overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper)
  (exactPresentation domain lower upper).forward.value.thenMap (path.displayed.reindexFamilyMap
    (relativeProof domain lower upper)).value

theorem displayedProof_parameter {d : Nat} (input : (smallIdentityFamily domain lower upper).family.total.At d) :
    ((displayedProof domain lower upper).apply input).1 = (relativeProof domain lower upper).apply input.1 :=
  congrArg (relativeProof domain lower upper).apply ((exactPresentation domain lower upper).forward.over input)

theorem displayedProof_reads {d : Nat} (input : (smallIdentityFamily domain lower upper).family.total.At d) :
    let path := overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper)
    (displayedProof domain lower upper).apply input =
      (SmallDisplayedPaths.encodeMap (predicate domain) path).apply
        (((SmallDisplayedPaths.fibrant (predicate domain) path).family.reindexFamilyMap
          (relativeProof domain lower upper)).value.apply input) :=
  compactReindex_reads (predicate domain)
    (overLine (relativeLine domain lower upper) (predicate domain) (relativeEnds domain lower upper))
    (relativeProof domain lower upper) input

/-- Both signed equations are those of the supplied independently
checked displayed members, at the original displayed parameter. -/
theorem displayedProof_signed {d : Nat} (input : (smallIdentityFamily domain lower upper).family.total.At d)
    (side : Bool) :
    (predicate domain).family.total.restrict ((displayedProof domain lower upper).apply input).2.value (CubeSub.close side) =
      ((relativeEnds domain lower upper).lift side).apply input.1.1 := by
  have relativeAt : ((relativeProof domain lower upper).apply input.1).1 = input.1.1 :=
    (SignatureKaposiKovacsDisplayedRelativeIdentity.proofLifter over (identity domain lower upper).ambient
      (identity domain lower upper).line (fun _ => rfl)).lift_parameter input.1.1 ((originalProof domain lower upper).apply input.1) (originalProof_parameter domain lower upper input.1)
  exact (((displayedProof domain lower upper).apply input).2.endpoint side).trans
    (congrArg ((relativeEnds domain lower upper).lift side).apply
      ((congrArg Sigma.fst (displayedProof_parameter domain lower upper input)).trans relativeAt))

/-- The encoded small displayed value retains the whole original
checked proof, not only its endpoint equations. -/
theorem displayedProof_native_cube {d : Nat} (input : (smallIdentityFamily domain lower upper).family.total.At d) :
    ((ambient domain.code).family.reindexFamilyMap over).value.apply
      ((predicate domain).family.projection.apply ((displayedProof domain lower upper).apply input).2.value) =
    ((originalProof domain lower upper).apply input.1).2.value := by
  let displayed := (displayedProof domain lower upper).apply input
  have actual := congrArg (fun map => map.apply input.1) (relativeProof_exact domain lower upper)
  refine (congrArg ((ambient domain.code).family.reindexFamilyMap over).value.apply displayed.2.atLine).trans ?_
  refine (congrArg (fun p : (relativeLine domain lower upper).displayed.total.At d =>
    ((ambient domain.code).family.reindexFamilyMap over).value.apply p.2.value)
      (displayedProof_parameter domain lower upper input)).trans ?_
  exact congrArg (fun p : (identity domain lower upper).line.displayed.total.At d => p.2.value) actual

/-- Instantiating the displayed code witness is evaluation on the
exact original decoded proof used by the small display. -/
theorem checked_predicate_apply {Ω : Context.{u}} (parameter : Map Ω Δ)
    (member : Map Ω (decodedProof domain lower upper).family.total)
    (overMember : member.thenMap (decodedProof domain lower upper).family.projection = parameter) :
    (memberIdentityChecked domain lower upper).witness.apply parameter
      (member.thenMap (Russell.decoded.reindexFamilyMap (codeInPrefix domain lower upper)).value)
      (congrArg (fun map => map.thenMap (codeInPrefix domain lower upper)) overMember) =
    member.thenMap (smallIdentityFamily domain lower upper).classify :=
  abstractWitness_apply (codeInPrefix domain lower upper) (smallIdentityFamily domain lower upper).classify
    parameter member overMember

/-- The motive may decode the output right away in the same Russell
universe. Its chosen Kan operations agree with the compact path-over
pulled back to the exact selected proof. -/
theorem checked_predicate_decodes {Ω : Context.{u}} (parameter : Map Ω Δ)
    (member : Map Ω (decodedProof domain lower upper).family.total)
    (overMember : member.thenMap (decodedProof domain lower upper).family.projection = parameter) :
    Russell.decodeFibrant ((memberIdentityChecked domain lower upper).witness.apply parameter
      (member.thenMap (Russell.decoded.reindexFamilyMap (codeInPrefix domain lower upper)).value)
      (congrArg (fun map => map.thenMap (codeInPrefix domain lower upper)) overMember)) =
    (smallIdentityFamily domain lower upper).reindex member := by
  have code := checked_predicate_apply domain lower upper parameter member overMember
  have reindexed := ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose
    (smallIdentityFamily domain lower upper).classify member).symm
  exact (congrArg Russell.decodeFibrant code).trans
    (reindexed.trans (congrArg (fun family => family.reindex member) (Russell.decodeFibrant_classify _)))

end IdentityCode

end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedSmallIdentity
