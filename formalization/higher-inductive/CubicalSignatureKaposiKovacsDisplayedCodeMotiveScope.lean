import CubicalSignatureKaposiKovacsDisplayedCodePathField
import CubicalSignatureKaposiKovacsDisplayedGeneralCodeMotiveJ
import CubicalSignatureKaposiKovacsDisplayedMotiveScope

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeMotiveScope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedCodePathField (DeclaredPath promote_abstractUniversal)
open SignatureKaposiKovacsDisplayedCodeWeakening (recheck recheck_name shift)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (Codes readCode)
open SignatureKaposiKovacsDisplayedMotiveScope (Opening)
open SignatureKaposiKovacsDisplayedGeneralCodeMotive (openedScope openedDisplay openedErase PathInput)
open SignatureKaposiKovacsDisplayedVaryingJ
  (binder motiveCode motive_reads motive_endpoint displayedPointed pointPredicate
   liftedEndpoint liftedPoint_predicate promotedPoint promoted_recheck promoteWitness readPointPredicate
   universalPredicates universalBody)
open SignatureKaposiKovacsDisplayedInfinitaryCodes (abstractWitness)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource : RawTerm} (domain : CheckedCode host over domainSource)

def motiveParameter : Map (openedDisplay domain) P :=
  ⟨fun value => value.parameter, fun _ _ => rfl⟩

theorem opening_square :
    (motiveParameter domain).thenMap over = (openedErase domain).thenMap (binder domain).forget :=
  Map.equal_of_apply_eq fun _ => rfl

def opening : Opening over :=
  ⟨binder domain, openedDisplay domain, openedErase domain, motiveParameter domain, opening_square domain⟩

theorem endpoint_names :
    (liftedEndpoint domain).thenMap (universalPredicates.{u}).family.projection =
      (openedErase domain).thenMap (motiveCode domain).name := by
  apply Map.equal_of_apply_eq
  intro d entry
  have reaches := congrArg Sigma.snd ((pointPredicate domain).family.projection.natural entry.path (CubeSub.close true))
  exact reaches.trans (congrArg (fun m => m.apply ((openedErase domain).apply entry)) (motive_endpoint domain).symm)

/-- The opened universe endpoint uses the predicate at the signed
endpoint of the actual lifted proof. -/
def boundEndpointCode : CheckedCode host (openedErase domain) (.variable 1) :=
  ⟨motiveCode domain, motive_reads domain,
    abstractWitness _ (universalBody _ (liftedEndpoint domain) (endpoint_names domain))⟩

/-- The bound universe proof is the entire chosen displayed cube in the opened motive context. -/
def boundCodeProof : DeclaredPath (host := host) (over := openedErase domain) (.variable 0) where
  native := SignatureLexical.boundCodeLine domain.code.name
  checked := rfl
  cube entry := (readPointPredicate domain).apply entry.path
  natural entry sub := (readPointPredicate domain).natural entry.path sub.lift
  nativeCube _ := rfl
  face
    | false => (motiveParameter domain).thenMap (promotedPoint domain)
    | true => liftedEndpoint domain
  atFace entry side := by
    cases side
    · exact ((readPointPredicate domain).natural entry.path (CubeSub.close false)).symm.trans
        ((congrArg (readPointPredicate domain).apply entry.starts).trans (liftedPoint_predicate domain entry.parameter))
    · exact ((readPointPredicate domain).natural entry.path (CubeSub.close true)).symm

theorem bound_code_proof_lower : (boundCodeProof domain).face false =
    (motiveParameter domain).thenMap (promotedPoint domain) := rfl

theorem bound_code_proof_upper : (boundCodeProof domain).face true = liftedEndpoint domain := rfl

theorem bound_endpoint_promoted : promoteWitness (boundEndpointCode domain).witness = liftedEndpoint domain :=
  promote_abstractUniversal _ (liftedEndpoint domain) (endpoint_names domain)

/-- An inherited checked lower code and the actual opened endpoint make the entire bound proof usable. -/
theorem boundProof_accepts {lower : CheckedCode host (openedErase domain) (shift 2 0 domainSource)}
    (rechecked : recheck (binder domain).forget (motiveParameter domain) (opening_square domain) domain (shift 2 0 domainSource) = some lower)
    (lowerConversion : host.identity.converts lower.code.name lower.code.name)
    (upperConversion : host.identity.converts (boundEndpointCode domain).code.name (boundEndpointCode domain).code.name) :
    ((boundCodeProof domain).checkInput lower (boundEndpointCode domain)).isSome := by
  have lowerName : (boundCodeProof domain).native.codeIdentity.first = lower.code.name :=
    (recheck_name (new := openedScope domain) (newOver := openedErase domain)
      (binder domain).forget (motiveParameter domain) (opening_square domain) domain (shift 2 0 domainSource) rechecked).symm
  have lowerChecked : host.identity.converts (boundCodeProof domain).native.codeIdentity.first lower.code.name := by
    rw [lowerName]
    exact lowerConversion
  have upperChecked : host.identity.converts (boundCodeProof domain).native.codeIdentity.next (boundEndpointCode domain).code.name :=
    upperConversion
  have lowerPredicate : (boundCodeProof domain).face false = promotedPoint lower :=
    (promoted_recheck (next := openedScope domain) (after := openedErase domain)
      (binder domain).forget (motiveParameter domain) (opening_square domain) domain lower rechecked).symm
  have upperPredicate : (boundCodeProof domain).face true = promotedPoint (boundEndpointCode domain) :=
    (bound_endpoint_promoted domain).symm
  rw [DeclaredPath.checkInput_replays lower (boundCodeProof domain) (boundEndpointCode domain) lowerChecked upperChecked lowerPredicate upperPredicate]
  rfl


def openedCodes (prior : Environment host over) : Environment host (openedErase domain) :=
  (opening domain).codes prior

def openedCodeReads (prior : Environment host over) : Codes host (openedErase domain)
  | .variable 1 => some (boundEndpointCode domain)
  | .variable index => (openedCodes domain prior).locals index
  | raw => (openedCodes domain prior).codes raw

/-- Read the written motive in its actual opened universe context,
with its endpoint and the weakened earlier declarations. -/
def readOpened (prior : Environment host over) (functions : Roots host over) (members : Members host over)
    (body : RawTerm) : Option (CheckedCode host (openedErase domain) body) :=
  readCode ((opening domain).roots functions) (openedCodeReads domain prior) ((opening domain).members members) body

/-- Replay a written reflexivity proof with the same checked endpoint
and with the host's native conversion at both faces. -/
def readReflexivePath {endpointSource : RawTerm} (endpoint : CheckedCode host over endpointSource) (proof : RawTerm) :
    Option (PathInput domain endpoint proof) := by
  classical
  exact if sameEndpoint : endpointSource = domainSource then
    if sameCode : (sameEndpoint ▸ endpoint : CheckedCode host over domainSource) = domain then
      if sameProof : proof = .codeRefl domainSource then
        match host.identity.decide domain.code.name domain.code.name with
        | .isTrue converts => some (by
          cases sameEndpoint
          cases sameProof
          change endpoint = domain at sameCode
          subst endpoint
          exact PathInput.reflexive domain converts)
        | .isFalse _ => none
      else none
    else none
  else none

theorem read_reflexive_path_replays (converts : host.identity.converts domain.code.name domain.code.name) :
    readReflexivePath domain domain (.codeRefl domainSource) = some (PathInput.reflexive domain converts) := by
  unfold readReflexivePath
  cases host.identity.decide domain.code.name domain.code.name with
  | isTrue _ => simp only [eq_self, dite_true, id_eq]
  | isFalse denied => exact (denied converts).elim

theorem read_reflexive_path_miss {endpointSource proof : RawTerm} (endpoint : CheckedCode host over endpointSource)
    (distinct : proof ≠ .codeRefl domainSource) : readReflexivePath domain endpoint proof = none := by
  unfold readReflexivePath
  split <;> try rfl
  split <;> try rfl

theorem read_reflexive_path_variable {endpointSource : RawTerm} (endpoint : CheckedCode host over endpointSource) (slot : Nat) :
    readReflexivePath domain endpoint (.variable slot) = none :=
  read_reflexive_path_miss domain endpoint (fun wrong => RawTerm.noConfusion wrong)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodeMotiveScope


namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host RawTerm Scope)
open SignatureKaposiKovacsDisplayedMotiveScope (Opening)
open SignatureLexicalTypeClosure (Value)

universe u

noncomputable section

variable {host : Host.{u}} {initial : Scope.{u}} {P : Context.{u}} {over : Map P initial.total}

/-- On an inherited variable, native checking follows from the actual shifted lexical slot. -/
def weakenMotive (opening : Opening over) {slot : Nat}
    (path : DeclaredPath (host := host) (over := over) (.variable slot)) :
    DeclaredPath (host := host) (over := opening.erase) (.variable (slot + 2)) := by
  apply path.reindex opening.binder.forget opening.parameter opening.commutes
  have original : (initial.locals[slot]?).bind Value.eraseCore = _ := path.checked
  cases found : initial.locals[slot]? with
  | none => simp [found] at original
  | some selected =>
    rw [found, Option.bind_some] at original
    change ((initial.underMotive opening.binder).locals[slot + 2]?).bind Value.eraseCore = _
    rw [Scope.underMotive_local, found, Option.map_some]
    exact eraseCore_weaken_path opening.binder.forget selected path.native original


end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedCodePathField.DeclaredPath
