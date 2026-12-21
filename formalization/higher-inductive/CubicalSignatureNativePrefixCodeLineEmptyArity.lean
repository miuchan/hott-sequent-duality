import CubicalSignatureNativeMixedCodeLineExtension

namespace NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEmptyArity

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape external)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativePrefixCodeLineLimits (Prescribed PathReady PullbackReady)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativePrefixUniverseModels (matchingMap)
open SignatureNativeMixedCodeLineExtension (Ready)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Pullback)

universe u

noncomputable section

private theorem family_unique {A : Context.{u}} (absent : ∀ {d : Nat}, A.At d → False)
    (first next : Fibrant.{u+1,u} A) : first = next := by
  have displays : first.family = next.family := Displayed.ext_fields
    (fun point => (absent point).elim) (fun {_ _ point} _ _ _ _ => (absent point).elim)
  rcases first with ⟨firstDisplay, firstKan⟩
  rcases next with ⟨nextDisplay, nextKan⟩
  change firstDisplay = nextDisplay at displays
  subst nextDisplay
  cases firstKan with
  | mk operations baseLaw natural full =>
    cases nextKan with
    | mk others nextLaw nextNatural nextFull =>
      have agrees : @operations = @others := funext fun _ => funext fun box => (absent box.cap.1).elim
      cases agrees
      rfl

variable {B : Context.{u}} (old : Prefix B) (S : Shape old.paths)

/-- Empty evaluated arity means absence of an actual generalized input in every old model. -/
def EmptyInputs : Prop := ∀ X : old.models.Obj, ∀ {d : Nat}, (S.space X).At d → False

variable (empty : EmptyInputs old S) (ends : Bool → Endpoint S)

include empty in
private theorem equal_prescribed (value : SignatureNativePrefixUniverseModels.Model (SignatureNativePrefixCylinders.cylinder S)) :
    Prescribed ends value :=
  fun _ => family_unique (empty value.old) _ _

include empty in
/-- The canonical whole path is already strictly compatible with every prescribed
    endpoint display, since the endpoint operations have no input box. -/
theorem path {X Y : Model ends} (f : Arrow X Y) : PathReady f := {
  prescribed := equal_prescribed old S empty ends _
  left _ := Map.equal_of_apply_eq fun point => (empty _ point.1).elim
  right _ := Map.equal_of_apply_eq fun point => (empty _ point.1).elim
  graph _ := Map.equal_of_apply_eq fun point => (empty X.old point.1).elim }

/-- Every chosen pullback cone is sent to a literal pullback of empty arities. -/
def arityPullback {X Y Z : old.models.Obj} {a : old.models.Hom X Z} {b : old.models.Hom Y Z}
    (cone : Pullback a b) : AtPullback S cone where
  square := Map.equal_of_apply_eq fun point => (empty cone.apex point).elim
  unpack := ⟨fun point => (empty X point.val.1).elim, fun point _ => (empty X point.val.1).elim⟩
  unpack_left := Map.equal_of_apply_eq fun point => (empty X point.val.1).elim
  unpack_right := Map.equal_of_apply_eq fun point => (empty X point.val.1).elim
  unpack_pair point := (empty cone.apex point).elim

include empty in
/-- The actual whole matching pullback is already strictly endpoint-compatible. -/
theorem pullback {X Y Z : Model ends} (a : Arrow X Z) (b : Arrow Y Z) (cone : Pullback a.native.old b.native.old)
    (kan : Kan Cofibrations.original (matchingMap b.native)) : PullbackReady a b cone kan := {
  prescribed := equal_prescribed old S empty ends _
  left _ := Map.equal_of_apply_eq fun point => (empty cone.apex point.1).elim
  right _ := Map.equal_of_apply_eq fun point => (empty cone.apex point.1).elim }

/-- Any empty arity admits the fully specified code-line extension, with its original
    canonical paths and both forms of matching pullback. -/
def ready : Ready old ends where
  unitEnds _ := family_unique (empty old.terminal.obj) _ _
  path := path old S empty ends
  arity a b fib := arityPullback old S empty (old.pullback a b fib).1.cone
  pullback a b fib := pullback old S empty ends a b (old.pullback a.native.old b.native.old fib.1).1.cone fib.2
  arityMarked a b mark := arityPullback old S empty (old.markedPullback a b mark).val.cone
  markedPullback a b mark := pullback old S empty ends a b (old.markedPullback a.native.old b.native.old mark.1).val.cone
    (Classical.choice mark.2).kan

def emptyContext : Context.{u} where
  At _ := PEmpty.{u+2}
  restrict point _ := point.elim
  identity point := point.elim
  compose point _ _ := point.elim
  congruent point _ _ _ := point.elim

def constantEmpty : Shape old.paths := external old.paths emptyContext

def constantReady (ends : Bool → Endpoint (constantEmpty old)) : Ready old ends :=
  ready old (constantEmpty old) (fun _ {_} point => point.elim) ends

end
end NatCubical.Glue.Sections.SignatureNativePrefixCodeLineEmptyArity
