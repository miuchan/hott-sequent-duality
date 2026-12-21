import CubicalSignatureKaposiKovacsDisplayedMotiveScope
import CubicalSignatureKaposiKovacsDisplayedBetaReading

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureSurface (SectionAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead Reading)
open SignatureKaposiKovacsDisplayedDerivedJ (binder displayedPointed displayedPointedMap relativePointedMap pointPredicate)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember ambient relativeAmbient)
open SignatureKaposiKovacsDisplayedRules (Endpoints overLine memberProof)
open SignatureKaposiKovacsDisplayedBetaReading (Frame localMember decoded)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (castTotal cast_section_name)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)

def coreProof : CoreRead host (opened domain point) (.variable 0) :=
  ⟨proofCode domain point, nativeProof domain point, native_proof_reads domain point⟩

abbrev ProofSite := (decoded (coreProof domain point) (eraseOpening domain point)).family.total

abbrev proofParameter : Map (ProofSite domain point) (displayedOpening domain point) :=
  (decoded (coreProof domain point) (eraseOpening domain point)).family.projection

private abbrev nativeLine := (proofIdentity domain point).line

private def nativePath : Map (ProofSite domain point) (nativeLine domain point).displayed.total :=
  (SignatureLexical.decodedMap (eraseOpening domain point) (proofCode domain point)).value.thenMap
    ((castTotal (proofIdentity domain point).code_decodes).thenMap
      (SmallDisplayedPaths.encodeMap (proofIdentity domain point).ambient (nativeLine domain point)))

private theorem native_path_at {d : Nat} (entry : (ProofSite domain point).At d) :
    ((nativePath domain point).apply entry).1 = (eraseOpening domain point).apply entry.1 := by
  have keep {A B : Fibrant.{u+1,u} (nativeOpening domain point)} (same : A = B) (entry : A.family.total.At d) :
      ((castTotal same).apply entry).1 = entry.1 := by cases same; rfl
  exact (keep (proofIdentity domain point).code_decodes _).trans
    ((SignatureLexical.decodedMap (eraseOpening domain point) (proofCode domain point)).over entry)

private abbrev localProof := localMember (coreProof domain point) (eraseOpening domain point)

private theorem native_path_selected : (localProof domain point).term.name.thenMap (nativePath domain point) =
    (eraseOpening domain point).thenMap (memberProof (proofIdentity domain point) (nativeProof domain point)) := by
  let erase := eraseOpening domain point
  let code := proofCode domain point
  let identity := proofIdentity domain point
  let tail := (castTotal identity.code_decodes).thenMap (SmallDisplayedPaths.encodeMap identity.ambient identity.line)
  have actual : (localProof domain point).term.name.thenMap (SignatureLexical.decodedMap erase code).value =
      erase.thenMap (nativeProof domain point).term.name :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads erase code _
      (fun q => (nativeProof domain point).atParameter (erase.apply q)) entry
  exact (congrArg (fun name => name.thenMap tail) actual).trans
    (congrArg (fun name => erase.thenMap (name.thenMap (SmallDisplayedPaths.encodeMap identity.ambient identity.line)))
      (cast_section_name identity.code_decodes (nativeProof domain point)).symm)

private def absolute : PathLine (displayedOpening domain point) (ambient domain.code).family.projection where
  line entry := scope.total.restrict (over.apply entry.parameter) CubeSub.weaken
  natural entry sub := (restrict_weaken_lift scope.total (over.apply entry.parameter) sub).trans
    (congrArg (fun value => scope.total.restrict value CubeSub.weaken) (over.natural entry.parameter sub))
  endpoint side := ((displayedLine domain point).endpoint side).thenMap (eraseValue domain point)
  endpoint_at side entry := by
    have projected := (displayedLine domain point).endpoint_at side entry
    have native := congrArg over.apply projected
    exact native.trans ((over.natural (P.restrict entry.parameter CubeSub.weaken) (CubeSub.close side)).symm.trans
      (congrArg (fun value => scope.total.restrict value (CubeSub.close side)) (over.natural entry.parameter CubeSub.weaken).symm))

private abbrev ordinaryMap := (SignatureLexical.decodedMap (openingForget domain point) domain.code.name).value

set_option backward.isDefEq.respectTransparency false in
private theorem absolute_end {d : Nat} (entry : (displayedOpening domain point).At d) (side : Bool) :
    (ordinaryMap domain point).apply (((nativeLine domain point).endpoint side).apply ((eraseOpening domain point).apply entry)) =
      ((absolute domain point).endpoint side).apply entry := by
  cases side
  · let forget := openingForget domain point
    have read := SignatureLexical.member_reads forget domain.code.name (forget.thenMap point.member.term.name)
      (fun q => point.member.atParameter (forget.apply q)) ((eraseOpening domain point).apply entry)
    have shown := congrArg (fun name => name.apply entry.parameter) point.projects
    exact read.trans (((relativePointedMap domain point).point entry.parameter).symm.trans
      (congrArg (relativePointedMap domain point).values.value.apply shown.symm))
  · have read := SignatureLexical.member_reads (openingForget domain point) domain.code.name (binder domain point).endpoint
      (binder domain point).endpoint_over ((eraseOpening domain point).apply entry)
    exact read.trans ((eraseValue domain point).natural entry.path (CubeSub.close true))

set_option maxHeartbeats 1200000 in
private def absolutePath : Map (ProofSite domain point) (absolute domain point).displayed.total where
  apply entry :=
    let raw := (nativePath domain point).apply entry
    ⟨entry.1, ⟨(ordinaryMap domain point).apply raw.2.value, by
      have parameter := native_path_at domain point entry
      have atLine := congrArg (openingForget domain point).apply raw.2.atLine
      exact ((SignatureLexical.decodedMap (openingForget domain point) domain.code.name).over raw.2.value).trans
        (atLine.trans (((openingForget domain point).natural raw.1 CubeSub.weaken).trans
          (congrArg (fun name => scope.total.restrict ((openingForget domain point).apply name) CubeSub.weaken) parameter))),
      fun side => by
        have endpoint := congrArg (ordinaryMap domain point).apply (raw.2.endpoint side)
        have agrees := congrArg (fun name => (ordinaryMap domain point).apply (((nativeLine domain point).endpoint side).apply name))
          (native_path_at domain point entry)
        exact ((ordinaryMap domain point).natural raw.2.value (CubeSub.close side)).trans
          (endpoint.trans (agrees.trans (absolute_end domain point entry.1 side)))⟩⟩
  natural entry sub := Sigma.ext rfl (PathLine.Member.heq_value rfl
    (((ordinaryMap domain point).natural ((nativePath domain point).apply entry).2.value sub.lift).trans
      (congrArg (fun q => (ordinaryMap domain point).apply q.2.value) ((nativePath domain point).natural entry sub))))

private def displayShape : PathLine.LinePull (absolute domain point) (proofParameter domain point) over where
  line entry := P.restrict entry.1.parameter CubeSub.weaken
  natural entry sub := restrict_weaken_lift P entry.1.parameter sub
  over entry := (over.natural entry.1.parameter CubeSub.weaken).symm

private abbrev pullMap := (ambient domain.code).family.reindexFamilyMap over
private abbrev pullLift := (ambient domain.code).family.reindexLift over
private abbrev relative := (displayShape domain point).path (pullMap domain) (pullLift domain)
private abbrev relativeMap := (displayShape domain point).pathMap (pullMap domain) (pullLift domain)
private abbrev relativeLift := (displayShape domain point).pathLift (pullMap domain) (pullLift domain)

private def relativePath : Map (ProofSite domain point) (relative domain point).displayed.total :=
  liftMap (relativeLift domain point) (Map.identityMap _) (absolutePath domain point) (fun _ => rfl)

private theorem relative_parameter {d : Nat} (entry : (ProofSite domain point).At d) :
    ((relativePath domain point).apply entry).1 = entry :=
  (relativeLift domain point).lift_parameter entry ((absolutePath domain point).apply entry) rfl

set_option backward.isDefEq.respectTransparency false in
private theorem selected_path {d : Nat} (entry : (displayedOpening domain point).At d) :
    ((relativePath domain point).apply ((localProof domain point).term.name.apply entry)).2.value =
      (pointPredicate domain).family.projection.apply entry.path := by
  let selected := (localProof domain point).term.name.apply entry
  have atParameter : selected.1 = entry := (localProof domain point).atParameter entry
  apply (pullLift domain).ext
  · have base := congrArg (fun name : (ProofSite domain point).At d => P.restrict name.1.parameter CubeSub.weaken)
      (relative_parameter domain point selected)
    have atLine := ((relativePath domain point).apply selected).2.atLine
    change (relativeAmbient over domain.code).family.projection.apply ((relativePath domain point).apply selected).2.value =
      P.restrict ((relativePath domain point).apply selected).1.1.parameter CubeSub.weaken at atLine
    exact (atLine.trans base).trans
      ((congrArg (fun name : (displayedOpening domain point).At d => P.restrict name.parameter CubeSub.weaken) atParameter).trans entry.along.symm)
  · have project := congrArg (fun proof : (absolute domain point).displayed.total.At d => proof.2.value)
      ((relativeLift domain point).lift_value selected ((absolutePath domain point).apply selected) rfl)
    have actual := congrArg (fun name => (ordinaryMap domain point).apply (name.apply entry).2.value)
      (native_path_selected domain point)
    exact project.trans (actual.trans (displayed_proof_reads domain point entry).symm)

private def ends : Endpoints (relative domain point) (pointPredicate domain) where
  lift side := (proofParameter domain point).thenMap ((displayedLine domain point).endpoint side)
  projects side entry := by
    apply (pullLift domain).ext
    · have shown := (displayedLine domain point).endpoint_at side entry.1
      exact shown.trans (((relative domain point).endpoint_at side entry).symm)
    · exact ((displayShape domain point).endpoint_maps (pullMap domain) (pullLift domain) side entry).symm

private abbrev compactLine := (overLine (relative domain point) (pointPredicate domain) (ends domain point)).precompose
  (relativePath domain point)

set_option maxHeartbeats 1500000 in
/-- The proof slot is displayed by a family over all decoded native
proofs of the opened endpoints. Its known member is the actual whole
bound path. -/
def proofFrame : Frame (coreProof domain point) (eraseOpening domain point) where
  site := (relativeAmbient over domain.code).family.total
  motive := pointPredicate domain
  line := compactLine domain point
  path := {
    apply entry :=
      let selected := (localProof domain point).term.name.apply entry
      ⟨selected, ⟨entry.path, (selected_path domain point entry).symm, fun side =>
        (displayed_proof_faces domain point entry side).trans
          (congrArg ((displayedLine domain point).endpoint side).apply
            (((congrArg Sigma.fst (relative_parameter domain point selected)).trans
              ((localProof domain point).atParameter entry)).symm))⟩⟩
    natural entry sub := Sigma.ext ((localProof domain point).term.name.natural entry sub)
      (PathLine.Member.heq_value ((localProof domain point).term.name.natural entry sub) rfl) }
  overProof := Map.equal_of_apply_eq fun _ => rfl

def proofReading : Reading host (current := opened domain point) (eraseOpening domain point) (.variable 0) :=
  (proofFrame domain point).reading

/-- After selecting the actual proof, the compact line uses its full
underlying cube and the original displayed endpoints. -/
abbrev selectedProofLine := (proofFrame domain point).line.precompose (localProof domain point).term.name

theorem proof_selected_line {d : Nat} (entry : (displayedOpening domain point).At d) :
    (selectedProofLine domain point).line entry = (pointPredicate domain).family.projection.apply entry.path :=
  selected_path domain point entry

theorem proof_selected_parameter {d : Nat} (entry : (displayedOpening domain point).At d) :
    ((selectedProofLine domain point).line entry).1 = P.restrict entry.parameter CubeSub.weaken :=
  (congrArg Sigma.fst (proof_selected_line domain point entry)).trans entry.along

theorem proof_selected_endpoint (side : Bool) : (selectedProofLine domain point).endpoint side =
    (displayedLine domain point).endpoint side := by
  apply Map.equal_of_apply_eq
  intro d entry
  let selected := (localProof domain point).term.name.apply entry
  have parameter := (congrArg Sigma.fst (relative_parameter domain point selected)).trans
    ((localProof domain point).atParameter entry)
  exact congrArg ((displayedLine domain point).endpoint side).apply parameter

theorem proof_reading_whole {d : Nat} (entry : (displayedOpening domain point).At d) :
    (((proofFrame domain point).encoded.apply entry).2).value = entry.path :=
  congrArg (fun name => (name.apply entry).2.value) (proofFrame domain point).encoded_exact

theorem proof_reading_faces {d : Nat} (entry : (displayedOpening domain point).At d) (side : Bool) :
    (displayedPointed domain point).total.restrict (((proofFrame domain point).encoded.apply entry).2).value
      (CubeSub.close side) = ((displayedLine domain point).endpoint side).apply entry := by
  rw [proof_reading_whole domain point entry]
  exact displayed_proof_faces domain point entry side

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
