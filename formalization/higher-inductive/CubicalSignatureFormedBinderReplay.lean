import CubicalSignatureFormedValueReplay
import CubicalSignatureMemberIdentityProofSubstitution

namespace NatCubical.Glue.Sections.SignatureFormedBinderReplay

open SignatureIdentityCompiler (Binder Context MemberIdentity)
open SignatureSurface (MemberAt SectionAt Term)
open SignatureComputationScopeReindex (RespectsBasedLocals)
open SignatureLexicalChartReindex (MemberChart observeMember observe_lift)
open SignatureBasedSourceReindex (binderOf pointed forgetMap universeRead decoded_map_read)
open SignatureFormedValueReplay (CoreChart ValueChart)
open SignatureBoundUniverseReplay (namedCodeProof_reads)
open SignatureLexicalRecheckAssembly (BinderReplay binderReplay_of_point_charts)
open ConstructorIdentityIntegration (NamedLine)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {Γ Δ : Context.{u}} (change : Map Δ Γ)

private theorem line_ext {A B : Context.{u}} (first next : NamedLine A B)
    (values : @first.value = @next.value) (ends : first.endpoint = next.endpoint) : first = next := by
  cases first
  cases next
  cases values
  cases ends
  rfl

/-- A universe binder exposes the entire generic path and its actual
new endpoint in the two fresh lexical positions. -/
theorem codes (name : Map Γ russellUniverse.{u}) :
    let old := Binder.codes name
    let next := binderOf change old
    let under := (forgetMap change old).value
    CoreChart under (SignatureLexical.bound old).1 (SignatureLexical.bound next).1 ∧
      CoreChart under (SignatureLexical.bound old).2 (SignatureLexical.bound next).2 := by
  dsimp only
  refine ⟨.line ?_, .code ?_⟩
  · rw (config := { transparency := .default }) [namedCodeProof_reads, namedCodeProof_reads]
    apply line_ext
    · rfl
    · funext side
      cases side <;> rfl
  · rfl

section SmallProof

variable {A P : Context.{u}} (parameter : Map P A) (code : Map A russellUniverse.{u})
  (line : NamedLine P (Russell.decodeFibrant code).family.total)
  (along : ∀ {d} (sample : P.At d), (line.value sample).1 = A.restrict (parameter.apply sample) CubeSub.weaken)

set_option hygiene false in
local notation "Identity" => SignatureLexical.identity parameter code line along

private def smallMember : MemberAt (Identity).code :=
  cast (congrArg SectionAt (Identity).code_decodes.symm) (SignatureLexical.proof parameter code line along)

private theorem endpoint_observe (side : Bool) :
    ((Identity).line.endpoint side).thenMap (universeRead (Identity).type) =
      (line.endpoint side).thenMap (universeRead code) := by
  have fits (side : Bool) {d : Nat} (sample : P.At d) :
      ((line.endpoint side).apply sample).1 = parameter.apply sample :=
    (congrArg (fun value => value.1) (line.end_at sample side).symm).trans
      ((congrArg (fun value => A.restrict value (CubeSub.close side)) (along sample)).trans
        (restrict_weaken_close A (parameter.apply sample) side))
  cases side
  · exact observe_lift _ _ _ (fits false)
  · exact observe_lift _ _ _ (fits true)

private theorem smallMember_cube {d : Nat} (sample : P.At d) :
    ((Identity).proofDecode.apply ((smallMember parameter code line along).term.name.apply sample)).2.value =
      SignatureLexical.path parameter code line along sample := by
  have decoded : cast (congrArg SectionAt (Identity).code_decodes) (smallMember parameter code line along) =
      SignatureLexical.proof parameter code line along := by
    unfold smallMember
    rw [cast_cast]
    rfl
  have named := (Identity).proof_decode_eq_member (smallMember parameter code line along)
  rw [decoded] at named
  let payload : (Identity).line.Member sample :=
    ⟨SignatureLexical.path parameter code line along sample, SignatureLexical.path_at parameter code line along sample,
      fun side => by cases side <;> exact SignatureLexical.path_end parameter code line along sample _⟩
  exact (congrArg (fun map => (map.apply sample).2.value) named).trans
    (congrArg PathLine.Member.value (SmallDisplayedPaths.Member.encode_decode (family := (Identity).ambient) payload))

private theorem path_observe {d : Nat} (sample : P.At d) :
    (universeRead (parameter.thenMap code)).apply (SignatureLexical.path parameter code line along sample) =
      (universeRead code).apply (line.value sample) :=
  (congrArg (fun name => name.apply (SignatureLexical.path parameter code line along sample))
    (decoded_map_read parameter code)).symm.trans
    (congrArg (universeRead code).apply (SignatureLexical.path_reads parameter code line along sample))

end SmallProof

section MemberBinder

variable (code : Map Γ russellUniverse.{u})
  (start : Map Γ (Russell.decodeFibrant code).family.total)
  (startAt : ∀ {d : Nat} (sample : Γ.At d), (start.apply sample).1 = sample)

set_option hygiene false in
local notation "Old" => Binder.members code start startAt
set_option hygiene false in
local notation "Next" => binderOf change (Old)
set_option hygiene false in
local notation "Under" => (forgetMap change (Old)).value
set_option hygiene false in
local notation "MovedCode" => change.thenMap code
set_option hygiene false in
local notation "Point" => SignatureLexical.member change code (change.thenMap start) (fun sample => startAt (change.apply sample))
set_option hygiene false in
local notation "FirstLine" =>
  SignatureLexical.boundMemberLine code (⟨Term.named start, startAt⟩ : MemberAt code)
set_option hygiene false in
local notation "NextLine" =>
  SignatureLexical.boundMemberLine (MovedCode)
    (⟨Term.named (Point).term.name, (Point).atParameter⟩ : MemberAt (MovedCode))

set_option hygiene false in
local notation "FirstProof" => smallMember (Old).forget code (FirstLine) (fun sample => sample.along)
set_option hygiene false in
local notation "NextProof" => smallMember (Next).forget (MovedCode) (NextLine) (fun sample => sample.along)
set_option hygiene false in
local notation "FirstId" => SignatureLexical.identity (Old).forget code (FirstLine) (fun sample => sample.along)
set_option hygiene false in
local notation "NextId" => SignatureLexical.identity (Next).forget (MovedCode) (NextLine) (fun sample => sample.along)

private theorem endpoint_projects (side : Bool) {d : Nat} (sample : (Next).scope.At d) :
    (SignatureLexical.decodedMap change code).value.apply (((NextLine).endpoint side).apply sample) =
      ((FirstLine).endpoint side).apply ((Under).apply sample) := by
  cases side
  · exact (pointed change (Old)).point sample.parameter
  · exact ((SignatureLexical.decodedMap change code).value.natural sample.path (CubeSub.close true)).symm

private theorem endpoint_chart (side : Bool) :
    ((NextLine).endpoint side).thenMap (universeRead (MovedCode)) =
      ((Under).thenMap ((FirstLine).endpoint side)).thenMap (universeRead code) := by
  apply Map.equal_of_apply_eq
  intro d sample
  let chosen := ((NextLine).endpoint side).apply sample
  exact (congrArg (fun map => map.apply chosen) (decoded_map_read change code)).symm.trans
    (congrArg (universeRead code).apply (endpoint_projects change code start startAt side sample))

/-- The newest generic endpoint retains its exact Russell code and
universal decoded coordinates in the new based scope. -/
theorem members_endpoint :
    CoreChart (Under) (SignatureLexical.bound (Old)).2 (SignatureLexical.bound (Next)).2 := by
  refine .member ⟨rfl, ?_⟩
  let oldEnd := SignatureLexical.member (Old).forget code (Old).endpoint (Old).endpoint_over
  let nextEnd := SignatureLexical.member (Next).forget (MovedCode) (Next).endpoint (Next).endpoint_over
  change observeMember nextEnd = (Under).thenMap (observeMember oldEnd)
  exact (observe_lift (Next).forget (MovedCode) (Next).endpoint (Next).endpoint_over).trans
    ((endpoint_chart change code start startAt true).trans
      (congrArg (Under).thenMap (observe_lift (Old).forget code (Old).endpoint (Old).endpoint_over)).symm)

private theorem proof_identity :
    (FirstId).substitute (Under) = (NextId) := by
  refine MemberIdentity.eq_of_endpoints rfl ?_ ?_
  · exact ((FirstId).substitute_endpoint (Under) false).trans
      ((congrArg (Under).thenMap (endpoint_observe (Old).forget code (FirstLine) (fun sample => sample.along) false)).trans
        ((endpoint_chart change code start startAt false).symm.trans
          (endpoint_observe (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) false).symm))
  · exact ((FirstId).substitute_endpoint (Under) true).trans
      ((congrArg (Under).thenMap (endpoint_observe (Old).forget code (FirstLine) (fun sample => sample.along) true)).trans
        ((endpoint_chart change code start startAt true).symm.trans
          (endpoint_observe (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) true).symm))

set_option hygiene false in
local notation "SameIdentity" => proof_identity change code start startAt
set_option hygiene false in
local notation "Ambient" => (FirstId).namedAmbientProjection (Under) (NextId) (SameIdentity)
set_option hygiene false in
local notation "ProofMap" => (FirstId).namedProofProjection (Under) (NextId) (SameIdentity)

private theorem path_projects {d : Nat} (sample : (Next).scope.At d) :
    (Ambient).value.apply (SignatureLexical.path (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) sample) =
      SignatureLexical.path (Old).forget code (FirstLine) (fun sample => sample.along) ((Under).apply sample) := by
  let later := SignatureLexical.path (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) sample
  let original := SignatureLexical.path (Old).forget code (FirstLine) (fun sample => sample.along) ((Under).apply sample)
  let laterCube := (NextLine).value sample
  let oldCube := (FirstLine).value ((Under).apply sample)
  apply (Russell.decoded.reindexLift (FirstId).type).ext
  · exact ((Ambient).over later).trans
      ((congrArg (Under).apply (SignatureLexical.path_at (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) sample)).trans
        (((Under).natural sample CubeSub.weaken).symm.trans
          (SignatureLexical.path_at (Old).forget code (FirstLine) (fun sample => sample.along) ((Under).apply sample)).symm))
  · calc
      (universeRead (FirstId).type).apply ((Ambient).value.apply later) =
          (universeRead (NextId).type).apply later :=
        congrArg (fun name => name.apply later) ((FirstId).named_ambient_projection_read (Under) (NextId) (SameIdentity))
      _ = (universeRead (MovedCode)).apply laterCube :=
        path_observe (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) sample
      _ = (universeRead code).apply oldCube :=
        (congrArg (fun name => name.apply laterCube) (decoded_map_read change code)).symm
      _ = (universeRead (FirstId).type).apply original :=
        (path_observe (Old).forget code (FirstLine) (fun sample => sample.along) ((Under).apply sample)).symm

private theorem proof_section :
    (NextProof).term.name.thenMap (ProofMap).value = (Under).thenMap (FirstProof).term.name := by
  apply Map.equal_of_apply_eq
  intro d sample
  let value := (NextProof).term.name.apply sample
  apply (FirstId).proof_decode_injective
  · exact ((ProofMap).over value).trans
      ((congrArg (Under).apply ((NextProof).atParameter sample)).trans
        ((FirstProof).atParameter ((Under).apply sample)).symm)
  · have full := (FirstId).named_proof_projection_cube (Under) (NextId) (SameIdentity) value
    exact full.trans
      ((congrArg (Ambient).value.apply (smallMember_cube (Next).forget (MovedCode) (NextLine) (fun sample => sample.along) sample)).trans
        ((path_projects change code start startAt sample).trans
          (smallMember_cube (Old).forget code (FirstLine) (fun sample => sample.along) ((Under).apply sample)).symm))

/-- The newest small identity proof retains its strict code and its
whole decoded name, including the original scope's full path cube. -/
theorem members_proof :
    CoreChart (Under) (SignatureLexical.bound (Old)).1 (SignatureLexical.bound (Next)).1 := by
  refine .member ⟨(congrArg MemberIdentity.code (SameIdentity)).symm.trans ((FirstId).substitute_code (Under)), ?_⟩
  change (NextProof).term.name.thenMap (universeRead (NextId).code) =
    (Under).thenMap ((FirstProof).term.name.thenMap (universeRead (FirstId).code))
  have observed := (FirstId).named_proof_projection_read (Under) (NextId) (SameIdentity)
  exact (congrArg (NextProof).term.name.thenMap observed).symm.trans
    (congrArg (fun read => read.thenMap (universeRead (FirstId).code)) (proof_section change code start startAt))

end MemberBinder

/-- Both of the actual locals introduced by native based opening
satisfy the formed value relation under its Cartesian binder map. -/
theorem respectsBasedLocals : RespectsBasedLocals ValueChart := by
  intro Γ Δ change binder
  cases binder with
  | codes name =>
    obtain ⟨proof, endpoint⟩ := codes change name
    exact ⟨.core proof, .core endpoint⟩
  | members code start over =>
    exact ⟨.core (members_proof change code start over), .core (members_endpoint change code start over)⟩

/-- An independently checked target point determines the actual
binder, with the Cartesian map and both generic local charts. -/
theorem binderReplay : BinderReplay ValueChart CoreChart :=
  binderReplay_of_point_charts ValueChart CoreChart respectsBasedLocals
    (fun chart selected => chart.point_chart selected)

end
end NatCubical.Glue.Sections.SignatureFormedBinderReplay
