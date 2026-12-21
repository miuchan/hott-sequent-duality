import CubicalSignatureNativeRawTapeCompiler
import CubicalSignatureNativeCheckedLoopRoofContinuation

namespace NatCubical.Glue.Sections.SignatureNativeTapeArityGeometry

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head Tape)
open SignatureNativeCheckedLoopRoofContinuation (ArityIso)
open SignatureNativeCheckedTapeBoundaryReplay (Installation)
open SignatureNativeRelativeKanSmallness (Small SmallAt)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open CubicalMaps (Iso)

universe u

noncomputable section

variable {B : Context.{u}} {P Q : Prefix B} {first last : Scope.{u}}
  {start : Site P.paths first} {finish : Site Q.paths last} {host : Host.{u}}

/-- The chosen external input is kept at every earlier model, with
    each original change commuting with its chart to that input. -/
structure Constant (site : Site P.paths first) (A : Context.{u}) where
  chart : ∀ X, Iso (site.input.space X) A
  reads : ∀ {X Y} (f : P.models.Hom X Y),
    (site.input.change f).thenMap (chart Y).forward = (chart X).forward

private def identityIso (A : Context.{u}) : Iso A A :=
  ⟨Map.identityMap A, Map.identityMap A, fun _ => rfl, fun _ => rfl⟩

private def compose {A C D : Context.{u}} (e : Iso A C) (d : Iso C D) : Iso A D where
  forward := e.forward.thenMap d.forward
  backward := d.backward.thenMap e.backward
  backward_forward x := (congrArg e.backward.apply (d.backward_forward (e.forward.apply x))).trans
    (e.backward_forward x)
  forward_backward x := (congrArg d.forward.apply (e.forward_backward (d.backward.apply x))).trans
    (d.forward_backward x)

def Constant.external (P : Prefix B) (A : Context.{u}) :
    Constant (SignatureNativeCheckedLoopRoofContinuation.externalSite P A) A :=
  ⟨fun _ => identityIso A, fun _ => rfl⟩

def Constant.arityIso {A : Context.{u}} (fixed : Constant start A) : ArityIso start := by
  intro X Y f _
  let source := fixed.chart X
  let target := fixed.chart Y
  let reverse : Iso A (start.input.space Y) :=
    ⟨target.backward, target.forward, target.forward_backward, target.backward_forward⟩
  refine ⟨compose source reverse, Map.equal_of_apply_eq fun x => ?_⟩
  exact (congrArg target.backward.apply (congrArg (fun map => map.apply x) (fixed.reads f)).symm).trans
    (target.backward_forward (start.input.change f |>.apply x))

theorem Constant.small {A : Context.{u}} (fixed : Constant start A) (small : Small.{u} A) :
    ∀ X : P.models.Obj, Small.{u} (start.input.space X) := fun X d =>
  let e := fixed.chart X
  SmallAt.of_injective (@e.forward.apply d)
    (fun x y agrees => (e.backward_forward x).symm.trans ((congrArg e.backward.apply agrees).trans (e.backward_forward y)))
    (small d)

section Head

variable {written : RawType} (head : Head host start written)

/-- The actual installed arity map keeps all parameters at each model. -/
abbrev KeepsArity := ∀ X : head.next.models.Obj,
  {chart : Iso (head.bound.input.space X)
    (start.input.space (head.installation.restriction.functor.obj X)) //
    chart.forward = head.installation.arity.map X}

/-- A resolved endpoint can change the lexical site's arity. A resolved
    code line installs its family over the joint resolution and reads
    the lexical line at a selected argument, keeping the site's arity. -/
def Direct : Prop :=
  match head with
  | .resolvedEndpoint _ => False
  | _ => True

def directlyKeeps (direct : Direct head) : KeepsArity head := by
  cases head with
  | «universe» => exact fun _ => ⟨identityIso _, rfl⟩
  | lowered _ => exact fun _ => ⟨identityIso _, rfl⟩
  | represented _ => exact fun _ => ⟨identityIso _, rfl⟩
  | resolvedEndpoint _ => exact False.elim direct
  | codeLine _ => exact fun _ => ⟨identityIso _, rfl⟩
  | namedCodeLine _ => exact fun _ => ⟨identityIso _, rfl⟩
  | resolvedCodeLine _ _ => exact fun _ => ⟨identityIso _, rfl⟩

def Constant.advance {A : Context.{u}} (old : Constant start A) (keeps : KeepsArity head) :
    Constant head.bound A where
  chart X := compose (keeps X).val (old.chart (head.installation.restriction.functor.obj X))
  reads {X Y} f := by
    let geometry := head.installation
    let view := geometry.restriction.functor
    change (head.bound.input.change f).thenMap ((keeps Y).val.forward.thenMap (old.chart (view.obj Y)).forward) =
      (keeps X).val.forward.thenMap (old.chart (view.obj X)).forward
    apply Map.equal_of_apply_eq
    intro d x
    have compatible := congrArg (fun map => map.apply x) (geometry.arity.natural f)
    have preserved := congrArg (fun map => map.apply (geometry.arity.map X |>.apply x)) (old.reads (view.map f))
    rw [(keeps X).property, (keeps Y).property]
    exact (congrArg (old.chart (view.obj Y)).forward.apply compatible.symm).trans preserved

end Head

variable {source : RawSignature} (tape : Tape host start source finish)

def DirectTape : Prop := by
  induction tape with
  | nil => exact True
  | cons head _ tail => exact Direct head ∧ tail

theorem direct_append {R : Prefix B} {next : Scope.{u}} {stop : Site R.paths next} {rest : RawSignature}
    (tail : Tape host finish rest stop) (before : DirectTape tape) (after : DirectTape tail) :
    DirectTape (tape.append tail) := by
  induction tape with
  | nil => exact after
  | cons head following recurse => exact ⟨before.1, recurse tail before.2 after⟩

/-- Whole tapes of the direct head constructors inherit the original
    external input, its smallness, and the arity isomorphisms of all maps. -/
def Constant.alongDirect {A : Context.{u}} (old : Constant start A) (direct : DirectTape tape) :
    Constant finish A := by
  induction tape with
  | nil => exact old
  | cons head _ recurse => exact recurse (old.advance head (directlyKeeps head direct.1)) direct.2

end
end NatCubical.Glue.Sections.SignatureNativeTapeArityGeometry
