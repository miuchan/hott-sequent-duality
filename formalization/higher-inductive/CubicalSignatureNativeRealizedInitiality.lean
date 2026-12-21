import CubicalSignatureNativeRawRoofInitiality
import CubicalSignatureNativeGuardedHeadResolution
import CubicalSignatureSimplicialRealization

namespace NatCubical.Glue.Sections.SignatureNativeRealizedInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Tape Resolver Result compile)
open SignatureNativeGuardedHeadResolution (Choices)
open SignatureNativeRawRoofInitiality (Step sortStep)
open SignatureStrictAdjunctionRoofNerves (leftRoofs rightRoofs roofCounitHomotopy)
open SignatureSimplicialRealization (Realization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Inverse)
open OperationalHypercovers (Cocycle)

universe u v w

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)

abbrev Outgoing (P : Prefix B) (X : P.models.Obj) :=
  ∀ Y : P.models.Obj, Inverse (eval.roofPoint (Cocycle.category P.Marked X Y))

/-- Homotopy initiality uses contractibility under the realization
    interface. The object and the marked roofs belong to the actual
    prefix selected by the compiler. -/
structure Model (P : Prefix B) where
  object : P.models.Obj
  outgoing : Outgoing eval P object

def ofContraction (strict : SignatureNativeRawRoofInitiality.Model P) : Model eval P :=
  ⟨strict.object, fun target => eval.nervePoint (strict.outgoing target)⟩

/-- A native marked adjunction propagates realized initiality by the
    existing counit homotopy on the exact roof categories. -/
def alongFree (step : Step P Q) (prior : Model eval P) : Model eval Q where
  object := step.free.obj prior.object
  outgoing target := by
    let leftMarked {X Y : P.models.Obj} {f : P.models.Hom X Y} (marked : P.Marked f) := step.marked f marked
    let rightMarked {X Y : Q.models.Obj} {f : Q.models.Hom X Y} (marked : Q.Marked f) := step.forgetMarked f marked
    let before := rightRoofs step.adjunction P.Marked Q.Marked leftMarked rightMarked P.hypercovers prior.object target
    let after := leftRoofs step.adjunction P.Marked Q.Marked leftMarked prior.object target
    exact eval.retractPoint (prior.outgoing (step.forget.obj target)) before after
      (.step (roofCounitHomotopy step.adjunction P.Marked Q.Marked leftMarked rightMarked P.hypercovers prior.object target))

variable {host : Host.{u}} {first last : Scope.{u}} {site : Site P.paths first} {finish : Site Q.paths last}

/-- A local admission supplies the chosen field of the actual head,
    its exact lexical restriction, and a proof that it propagates
    realized initiality from the reached model. -/
structure HeadAdmission {written : RawType} (head : Head host site written) (start : P.models.Obj) where
  field : head.next.models.Obj
  retains : head.installation.restriction.functor.obj field = start
  propagate : Outgoing eval P start → Outgoing eval head.next field

def universeHead (site : Site P.paths first) (start : P.models.Obj) :
    HeadAdmission (host := host) eval (Head.universe (site := site)) start where
  field := (sortStep site.input).free.obj start
  retains := rfl
  propagate out := (alongFree eval (sortStep site.input) ⟨start, out⟩).outgoing

inductive Admitted (eval : Realization.{u+1,v,w} T) (host : Host.{u}) :
    {P Q : Prefix B} → {first last : Scope.{u}} → {site : Site P.paths first} → {finish : Site Q.paths last} →
      {written : RawSignature} → Tape host site written finish → P.models.Obj → Type (max (u+3) w) where
  | nil {P : Prefix B} {first : Scope.{u}} (site : Site P.paths first) (start : P.models.Obj) :
      Admitted eval host (.nil site) start
  | cons {P Q : Prefix B} {first last : Scope.{u}} {site : Site P.paths first} {finish : Site Q.paths last}
      {source : RawType} {later : RawSignature} {head : Head host site source}
      {tail : Tape host head.bound later finish} {start : P.models.Obj}
      (localTest : HeadAdmission eval head start) (rest : Admitted eval host tail localTest.field) :
      Admitted eval host (.cons head tail) start

namespace Admitted

variable {written : RawSignature} {tape : Tape host site written finish} {start : P.models.Obj}

def choices (ready : Admitted eval host tape start) : Choices host tape start := by
  induction ready with
  | nil site start => exact .nil site start
  | cons localTest _ rest => exact .cons localTest.field localTest.retains rest

def outgoing (ready : Admitted eval host tape start) (prior : Outgoing eval P start) :
    Outgoing eval Q (ready.choices).finalModel := by
  induction ready with
  | nil _ _ => exact prior
  | cons localTest _ rest => exact rest (localTest.propagate prior)

def model (ready : Admitted eval host tape start) (prior : Outgoing eval P start) : Model eval Q :=
  ⟨(ready.choices).finalModel, ready.outgoing eval prior⟩

theorem compile_admitted (ready : Admitted eval host tape start) (prior : Outgoing eval P start)
    (resolver : Resolver B host) (state : resolver.State site) (selected : tape.Fits resolver state) :
    ∃ result : Result resolver site written,
      compile resolver site state written = some result ∧ result.finalScope = last ∧
      checkSignature host first written = some result.finalScope ∧
      ∃ model : Model eval result.finalPrefix, result.tape.replay.restriction.functor.obj model.object = start :=
  ⟨⟨Q, last, finish, tape, tape.finalState resolver state⟩, tape.compile_replays resolver state selected, rfl,
    tape.checks, ready.model eval prior, (ready.choices).retains⟩

end Admitted
end
end NatCubical.Glue.Sections.SignatureNativeRealizedInitiality
