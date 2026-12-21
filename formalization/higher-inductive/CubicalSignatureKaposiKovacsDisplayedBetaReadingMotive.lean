import CubicalSignatureKaposiKovacsDisplayedBetaReading
import CubicalSignatureKaposiKovacsDisplayedRulesJ

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedBetaReading

open SignatureIdentityCompiler (Context Binder MotiveJudgement Expr)
open SignatureSurface (SectionAt MemberAt)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedDecodedSpine (CoreRead)
open SignatureKaposiKovacsDisplayedRulesJ (MotiveDisplay)
open BoundSides (CubeSub)
open BasedIdentity

universe u v

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {raw : RawTerm} {E : Context.{u}}
  {native : CoreRead host scope raw} {erase : Map E scope.total}

namespace Frame

variable {X : Presheaf.{v}} (motive : Fibrant.{v,u} X)
  (line : PathLine (decoded native erase).family.total motive.family.projection)

/-- A natural whole path with the chosen line and both signed ends
induces the dependent frame over the verified native proof. -/
def ofValue
    (cube : ∀ {d} (_entry : E.At d), motive.family.total.At (d+1))
    (natural : ∀ {d e} (entry : E.At d) (sub : CubeSub d e),
      motive.family.total.restrict (cube entry) sub.lift = cube (E.restrict entry sub))
    (projects : ∀ {d} (entry : E.At d), motive.family.projection.apply (cube entry) =
      line.line ((localMember native erase).term.name.apply entry))
    (faces : ∀ {d} (entry : E.At d) (side : Bool),
      motive.family.total.restrict (cube entry) (CubeSub.close side) =
        (line.endpoint side).apply ((localMember native erase).term.name.apply entry)) :
    Frame native erase where
  site := X
  motive := motive
  line := line
  path := ⟨fun entry => ⟨(localMember native erase).term.name.apply entry,
    ⟨cube entry, projects entry, faces entry⟩⟩, fun entry sub => Sigma.ext
      ((localMember native erase).term.name.natural entry sub) (PathLine.Member.heq_value
        ((localMember native erase).term.name.natural entry sub) (natural entry sub))⟩
  overProof := rfl

section Display

variable {pointed : PointedFamily.{u+1,u+1} E} {predicate : Fibrant.{u+1,v} pointed.total}
  {point : Map E predicate.family.total}
  {pointAt : ∀ {d} (entry : E.At d), predicate.family.projection.apply (point.apply entry) = pointed.point.apply entry}
  {ordinary : Motive.{u+1,u+1,u+1} pointed}
  (display : MotiveDisplay pointed predicate point pointAt ordinary)

/-- Compile the actual displayed motive's propositional computation.
The equations place the two ends and the whole selected line in the
dependent family indexed by the native proof. -/
def ofMotiveDisplay (line : PathLine (decoded native erase).family.total display.family.family.projection)
    (projects : ∀ {d} (entry : E.At d), display.family.family.projection.apply (display.totalMotive.beta entry) =
      line.line ((localMember native erase).term.name.apply entry))
    (lower : ∀ {d} (entry : E.At d),
      (line.endpoint false).apply ((localMember native erase).term.name.apply entry) =
        (display.totalMotive.betaLine.endpoint false).apply entry)
    (upper : ∀ {d} (entry : E.At d),
      (line.endpoint true).apply ((localMember native erase).term.name.apply entry) =
        display.method.apply entry) : Frame native erase :=
  ofValue display.family line (fun entry => display.totalMotive.beta entry) display.totalMotive.beta_natural projects
    (fun entry side => match side with
      | false => (display.totalMotive.beta_lower entry).trans (lower entry).symm
      | true => (display.totalMotive.beta_upper entry).trans (upper entry).symm)

variable (line : PathLine (decoded native erase).family.total display.family.family.projection)
  (projects : ∀ {d} (entry : E.At d), display.family.family.projection.apply (display.totalMotive.beta entry) =
    line.line ((localMember native erase).term.name.apply entry))
  (lower : ∀ {d} (entry : E.At d),
    (line.endpoint false).apply ((localMember native erase).term.name.apply entry) =
      (display.totalMotive.betaLine.endpoint false).apply entry)
  (upper : ∀ {d} (entry : E.At d),
    (line.endpoint true).apply ((localMember native erase).term.name.apply entry) = display.method.apply entry)

theorem motive_display_value {d : Nat} (entry : E.At d) :
    (((ofMotiveDisplay display line projects lower upper).encoded.apply entry).2).value =
      display.totalMotive.beta entry :=
  congrArg (fun map => (map.apply entry).2.value) (ofMotiveDisplay display line projects lower upper).encoded_exact

theorem motive_display_faces {d : Nat} (entry : E.At d) (side : Bool) :
    display.family.family.total.restrict
        (((ofMotiveDisplay display line projects lower upper).encoded.apply entry).2).value (CubeSub.close side) =
      (display.totalMotive.betaLine.endpoint side).apply entry := by
  rw [motive_display_value display line projects lower upper entry]
  cases side
  · exact display.totalMotive.beta_lower entry
  · exact display.totalMotive.beta_upper entry

end Display
end Frame

section NativeBeta

variable {binder : Binder scope.total} (motive : MotiveJudgement binder)
  (body : Expr motive.code) (method : Expr motive.method)
  (checked : RawTerm.elaborate host scope raw = some (.core (SignatureSurface.Binding.beta motive body method)))

private def betaSection : SectionAt motive.betaFamily :=
  ⟨⟨motive.computation, Expr.computation motive body method⟩, motive.computation_at⟩

/-- Uniform native evidence for either raw β rule. The checked source
may choose a member or a universe code as the point of induction. -/
def nativeBeta : CoreRead host scope raw :=
  ⟨motive.betaCode, cast (congrArg SectionAt motive.betaCode_decodes.symm) (betaSection motive body method), checked⟩

private def castTotal {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    Map A.family.total B.family.total := same ▸ Map.identityMap _

private theorem cast_section {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B)
    (member : SectionAt A) :
    (cast (congrArg SectionAt same) member).term.name = member.term.name.thenMap (castTotal same) := by
  cases same
  rfl

private theorem cast_inverse {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    (castTotal same.symm).thenMap (castTotal same) = Map.identityMap B.family.total := by
  cases same
  rfl

/-- Reading the actual native core member back through the chosen
classifier recovers the full originally computed native path. -/
def nativeWhole : Map scope.total motive.decoded.motive.betaLine.displayed.total :=
  (nativeBeta motive body method checked).member.term.name.thenMap ((castTotal motive.betaCode_decodes).thenMap
    (SmallDisplayedPaths.encodeMap motive.family motive.decoded.motive.betaLine))

theorem native_whole_value {d : Nat} (entry : scope.total.At d) :
    ((nativeWhole motive body method checked).apply entry).2.value = motive.decoded.motive.beta entry := by
  have restored : (nativeBeta motive body method checked).member.term.name.thenMap (castTotal motive.betaCode_decodes) =
      motive.computation :=
    (congrArg (fun map => map.thenMap (castTotal motive.betaCode_decodes))
      (cast_section motive.betaCode_decodes.symm (betaSection motive body method))).trans
      (congrArg motive.computation.thenMap (cast_inverse motive.betaCode_decodes))
  exact (congrArg (fun (map : Map scope.total motive.betaFamily.family.total) =>
    ((SmallDisplayedPaths.encodeMap motive.family motive.decoded.motive.betaLine).apply (map.apply entry)).2.value)
    restored).trans (motive.computation_line entry)

/-- Read any native proof in the beta code at a displayed prefix as
a full ordinary path, without changing its chosen fibre or its ends. -/
def genericNativePath (erase : Map E scope.total) :
    Map (Russell.decodeFibrant (erase.thenMap motive.betaCode)).family.total
      motive.decoded.motive.betaLine.displayed.total :=
  (SignatureLexical.decodedMap erase motive.betaCode).value.thenMap
    ((castTotal motive.betaCode_decodes).thenMap (SmallDisplayedPaths.encodeMap motive.family motive.decoded.motive.betaLine))

private theorem cast_projects {X : Context.{u}} {A B : Fibrant.{u+1,u} X} (same : A = B) :
    (castTotal same).thenMap B.family.projection = A.family.projection := by
  cases same
  rfl

theorem generic_native_parameter (erase : Map E scope.total) :
    (genericNativePath motive erase).thenMap motive.decoded.motive.betaLine.displayed.projection =
      (Russell.decodeFibrant (erase.thenMap motive.betaCode)).family.projection.thenMap erase := by
  have projects := congrArg (SignatureLexical.decodedMap erase motive.betaCode).value.thenMap
    (cast_projects motive.betaCode_decodes)
  exact projects.trans (Map.equal_of_apply_eq fun entry => (SignatureLexical.decodedMap erase motive.betaCode).over entry)

theorem generic_native_actual (erase : Map E scope.total) :
    (localMember (nativeBeta motive body method checked) erase).term.name.thenMap (genericNativePath motive erase) =
      erase.thenMap (nativeWhole motive body method checked) := by
  let native := nativeBeta motive body method checked
  have read : (localMember native erase).term.name.thenMap (SignatureLexical.decodedMap erase motive.betaCode).value =
      erase.thenMap native.member.term.name :=
    Map.equal_of_apply_eq fun entry => SignatureLexical.member_reads erase native.code
      (erase.thenMap native.member.term.name) (fun parameter => native.member.atParameter (erase.apply parameter)) entry
  exact congrArg (fun map => map.thenMap ((castTotal motive.betaCode_decodes).thenMap
    (SmallDisplayedPaths.encodeMap motive.family motive.decoded.motive.betaLine))) read

end NativeBeta

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedBetaReading
