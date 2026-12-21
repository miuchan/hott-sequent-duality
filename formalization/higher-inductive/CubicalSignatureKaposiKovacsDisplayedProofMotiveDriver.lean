import CubicalSignatureKaposiKovacsDisplayedProofMotiveReflexivity
import CubicalSignatureKaposiKovacsDisplayedMotiveProof
import CubicalSignatureKaposiKovacsDisplayedBetaReadingProofMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedCodeScopes (Environment)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedRecursiveArgument (Roots Members tryLiftAtCompatible)
open SignatureKaposiKovacsDisplayedRecursiveAtoms (MemberBetas)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember identity)
open SignatureKaposiKovacsDisplayedProofMotiveNative
  (Head EndpointReflexivity readHead openedBranch reflexiveBranch reflexive_operands nativeBeta)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  (prior : Environment host over) (functions : Roots host over) (members : Members host over)
  {domainSource pointSource methodSource : RawTerm} {slot : Nat}
  (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  (method : Reading host over methodSource)

/-- Select the actual two application branches and check their native
argument conversions in the opened and reflexive scopes. -/
def withNativeMotive {Output : Type (u+2)}
    (useMotive : ∀ (family : Head domain slot) (endpointAt : EndpointReflexivity domain point),
      host.identity.converts (proofCode domain point) (openedBranch domain point family endpointAt).target →
      host.identity.converts (identity domain point point).code (reflexiveBranch domain point family).target →
      Option Output) : Option Output := by
  classical
  exact do
    let family ← readHead domain slot
    if endpointAt : EndpointReflexivity domain point then
      if conversion : host.identity.converts (proofCode domain point) (openedBranch domain point family endpointAt).target then
        if reflexiveAt : host.identity.converts (identity domain point point).code (reflexiveBranch domain point family).target then
          useMotive family endpointAt conversion reflexiveAt
        else none
      else none
    else none

/-- Use the checked body in the actual opened context, including a
body rechecked after a declaration. The native cuts and the method
are checked at the same dependent types as in an ordinary read. -/
def readProofBetaWith (openedBody : Option
    (CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot))) :
    Option (Reading host over (.memberBeta domainSource pointSource (motiveSource slot) methodSource)) := by
  exact withNativeMotive domain point (slot := slot) fun family endpointAt conversion reflexiveAt => do
    let branch := openedBranch domain point family endpointAt
    let companion := reflexiveBranch domain point family
    let body ← openedBody
    let shown := ApplicationDisplay.ofCode domain point branch conversion body
    let alignment := reflexive_operands domain point family endpointAt conversion reflexiveAt (native_reflexive_proof domain point)
    let result := reflexiveChecked domain point branch conversion companion reflexiveAt shown alignment
    let checked ← tryLiftAtCompatible result method
    let verified := nativeBeta domain point family endpointAt conversion reflexiveAt result checked (native_reflexive_proof domain point)
    return betaReading domain point branch conversion companion reflexiveAt shown alignment checked verified

/-- Read the type of a reflexivity method and retain the opened body
that supplied its displayed predicate. -/
def readReflexiveMethod : Option
    (CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot) ×
      CheckedCode host over (reflexiveSource slot domainSource pointSource)) :=
  withNativeMotive domain point (slot := slot) fun family endpointAt conversion reflexiveAt => do
    let branch := openedBranch domain point family endpointAt
    let companion := reflexiveBranch domain point family
    let body ← readOpened domain point prior functions members (proofReading domain point) (motiveSource slot)
    let shown := ApplicationDisplay.ofCode domain point branch conversion body
    let alignment := reflexive_operands domain point family endpointAt conversion reflexiveAt (native_reflexive_proof domain point)
    return ⟨body, reflexiveChecked domain point branch conversion companion reflexiveAt shown alignment⟩

theorem readReflexiveMethod_replays {family : Head domain slot}
    (headRead : readHead domain slot = some family)
    (endpointAt : EndpointReflexivity domain point)
    (conversion : host.identity.converts (proofCode domain point) (openedBranch domain point family endpointAt).target)
    (reflexiveAt : host.identity.converts (identity domain point point).code (reflexiveBranch domain point family).target)
    {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)}
    (bodyRead : readOpened domain point prior functions members (proofReading domain point) (motiveSource slot) = some body) :
    let branch := openedBranch domain point family endpointAt
    let companion := reflexiveBranch domain point family
    let shown := ApplicationDisplay.ofCode domain point branch conversion body
    let alignment := reflexive_operands domain point family endpointAt conversion reflexiveAt (native_reflexive_proof domain point)
    readReflexiveMethod prior functions members domain point (slot := slot) =
      some ⟨body, reflexiveChecked domain point branch conversion companion reflexiveAt shown alignment⟩ := by
  unfold readReflexiveMethod withNativeMotive
  simp only [Option.bind_eq_bind, headRead, Option.bind_some, dite_eq_left endpointAt, dite_eq_left conversion,
    dite_eq_left reflexiveAt, bodyRead, Option.pure_def]

/-- Match the two native cuts, read the opened code by the ordinary
display evaluator and check the retained method at reflexivity. -/
def readProofBeta : Option (Reading host over (.memberBeta domainSource pointSource (motiveSource slot) methodSource)) :=
  readProofBetaWith domain point method (readOpened domain point prior functions members (proofReading domain point) (motiveSource slot))

theorem readProofBeta_native {result : Reading host over (.memberBeta domainSource pointSource (motiveSource slot) methodSource)}
    (_success : readProofBeta prior functions members domain point method = some result) :
    RawTerm.elaborate host scope (.memberBeta domainSource pointSource (motiveSource slot) methodSource) = some result.lexical :=
  result.checked

/-- Actual accepted operand and method readings suffice for the
outer checker. The comparison at reflexivity is supplied by the
strict substitution theorem for the native compact proof. -/
theorem readProofBetaWith_accepts {family : Head domain slot}
    (headRead : readHead domain slot = some family)
    (endpointAt : EndpointReflexivity domain point)
    (conversion : host.identity.converts (proofCode domain point) (openedBranch domain point family endpointAt).target)
    (reflexiveAt : host.identity.converts (identity domain point point).code (reflexiveBranch domain point family).target)
    {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)}
    {openedBody : Option (CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot))}
    (bodyRead : openedBody = some body)
    (methodRead :
      let branch := openedBranch domain point family endpointAt
      let companion := reflexiveBranch domain point family
      let shown := ApplicationDisplay.ofCode domain point branch conversion body
      let alignment := reflexive_operands domain point family endpointAt conversion reflexiveAt (native_reflexive_proof domain point)
      let result := reflexiveChecked domain point branch conversion companion reflexiveAt shown alignment
      (tryLiftAtCompatible result method).isSome) :
    (readProofBetaWith domain point (slot := slot) method openedBody).isSome := by
  unfold readProofBetaWith withNativeMotive
  simp only [Option.bind_eq_bind, headRead, Option.bind_some, dite_eq_left endpointAt, dite_eq_left conversion,
    dite_eq_left reflexiveAt, bodyRead]
  obtain ⟨lifted, found⟩ := Option.isSome_iff_exists.mp methodRead
  rw [found]
  rfl

theorem readProofBeta_accepts {family : Head domain slot}
    (headRead : readHead domain slot = some family)
    (endpointAt : EndpointReflexivity domain point)
    (conversion : host.identity.converts (proofCode domain point) (openedBranch domain point family endpointAt).target)
    (reflexiveAt : host.identity.converts (identity domain point point).code (reflexiveBranch domain point family).target)
    {body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)}
    (bodyRead : readOpened domain point prior functions members (proofReading domain point) (motiveSource slot) = some body)
    (methodRead :
      let branch := openedBranch domain point family endpointAt
      let companion := reflexiveBranch domain point family
      let shown := ApplicationDisplay.ofCode domain point branch conversion body
      let alignment := reflexive_operands domain point family endpointAt conversion reflexiveAt (native_reflexive_proof domain point)
      let result := reflexiveChecked domain point branch conversion companion reflexiveAt shown alignment
      (tryLiftAtCompatible result method).isSome) :
    (readProofBeta prior functions members domain point (slot := slot) method).isSome :=
  readProofBetaWith_accepts domain point method headRead endpointAt conversion reflexiveAt bodyRead methodRead

/-- A hosted read of the body at the actual point and the actual
opened lexical context. Its result certifies the original source. -/
abbrev MotiveBodyReads (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) :=
  ∀ {type pointSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource) (slot : Nat),
    Option (CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot))

private structure MotiveSite (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) where
  type : RawTerm
  pointSource : RawTerm
  domain : CheckedCode host over type
  point : LiftedMember over domain.code domain.witness host pointSource
  slot : Nat

private abbrev MotiveSite.Body (site : MotiveSite host over) :=
  CheckedCode host (scope := opened site.domain site.point) (eraseOpening site.domain site.point) (motiveSource site.slot)

set_option maxHeartbeats 1200000 in
/-- Retain a previously rechecked body at its exact method slot and
opened lexical context. The registry carries the native source proof. -/
def motiveBodyAt (body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)) :
    MotiveBodyReads host over := by
  classical
  exact fun {actualType actualPoint} annotation endpoint index =>
    let site : MotiveSite host over := ⟨domainSource, pointSource, domain, point, slot⟩
    let request : MotiveSite host over := ⟨actualType, actualPoint, annotation, endpoint, index⟩
    show Option (MotiveSite.Body request) from
      if agrees : site = request then some (cast (congrArg (fun key : MotiveSite host over => key.Body) agrees) body) else none

theorem motive_body_here (body : CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot)) :
    motiveBodyAt domain point body domain point slot = some body := by
  classical
  unfold motiveBodyAt
  dsimp only
  rw [dite_eq_left rfl]
  rfl

abbrev MethodBodyReads (host : Host.{u}) {scope : Scope.{u}} {P : Context.{u}} (over : Map P scope.total) :=
  ∀ {type pointSource methodSource : RawTerm} (domain : CheckedCode host over type)
    (point : LiftedMember over domain.code domain.witness host pointSource), Reading host over methodSource → ∀ slot : Nat,
    Option (CheckedCode host (scope := opened domain point) (eraseOpening domain point) (motiveSource slot))

def memberBetaReaderWithMethod (bodies : MethodBodyReads host over) : MemberBetas host over :=
  fun annotation selected method motive =>
    match motive with
    | .positiveApply (.positiveApply (.variable (slot+2)) (.variable 1)) (.variable 0) =>
      (tryLiftAtCompatible annotation selected).bind fun point =>
        readProofBetaWith annotation point (slot := slot) method (bodies annotation point method slot)
    | _ => none

def memberBetaReaderWith (bodies : MotiveBodyReads host over) : MemberBetas host over :=
  memberBetaReaderWithMethod fun {_ _ _} annotation point _ slot => bodies annotation point slot

theorem member_beta_method_replays (bodies : MethodBodyReads host over) (selected : Reading host over pointSource)
    (pointRead : tryLiftAtCompatible domain selected = some point)
    {result : Reading host over (.memberBeta domainSource pointSource (motiveSource slot) methodSource)}
    (found : readProofBetaWith domain point method (bodies domain point method slot) = some result) :
    memberBetaReaderWithMethod bodies domain selected method (motiveSource slot) = some result := by
  unfold memberBetaReaderWithMethod motiveSource firstApplication
  rw [pointRead]
  exact found

theorem member_beta_body_replays (bodies : MotiveBodyReads host over) (selected : Reading host over pointSource)
    (pointRead : tryLiftAtCompatible domain selected = some point)
    {result : Reading host over (.memberBeta domainSource pointSource (motiveSource slot) methodSource)}
    (found : readProofBetaWith domain point method (bodies domain point slot) = some result) :
    memberBetaReaderWith bodies domain selected method (motiveSource slot) = some result :=
  member_beta_method_replays domain point method (fun {_ _ _} annotation point _ slot => bodies annotation point slot)
    selected pointRead found

/-- Recognize the opened endpoint and proof in their actual syntax
and use the members synthesized by the outer recursive call. -/
def memberBetaReader : MemberBetas host over :=
  memberBetaReaderWith fun {_ _} annotation point slot =>
    readOpened annotation point prior functions members (proofReading annotation point) (motiveSource slot)

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
