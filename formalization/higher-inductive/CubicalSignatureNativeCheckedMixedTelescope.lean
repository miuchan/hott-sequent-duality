import CubicalSignatureNativePrefixGuardedEndpointSource
import CubicalSignatureNativeMixedCodeLineEvaluated
import CubicalSignatureNativePrefixComputedCodeIdentitySource
import CubicalSignatureNativePrefixCodeDerivationMotions

namespace NatCubical.Glue.Sections.SignatureNativeCheckedMixedTelescope

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm RawType RawSignature checkSignature)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixUniverseSource (bind)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeIdentitySource (Header)
open SignatureNativePrefixComputedCodeIdentitySource (endpoints)
open SignatureNativePrefixCodeLineEndpointPaths (ready)
open SignatureNativeMixedCodeLineEvaluated (Endpoints)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration)

universe u

noncomputable section

section Line

variable {B : Context.{u}} {old : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site old.paths scope}
  {first last : RawTerm} (lower : Meaning host site first) (upper : Meaning host site last)

def lineHeader : Header host scope first last :=
  ⟨lower.code, upper.code, lower.checked, upper.checked⟩

abbrev lineEnds := endpoints site (lineHeader lower upper) lower.action upper.action

variable {lower upper} (conditions : Endpoints old (lineEnds lower upper))

abbrev lineNext : Prefix B := SignatureNativeMixedCodeLineEvaluated.adjoin old conditions

/-- Extend the original checked scope using the actual selected cylinder.
    The two endpoint interpretations are the same ones used for its limits. -/
def lineBind : Site (lineNext conditions).paths (scope.bind (lineHeader lower upper).type) :=
  SignatureNativePrefixComputedCodeIdentitySource.bind site (lineHeader lower upper) lower.action upper.action
    (fun f => ready f conditions.paths)

end Line

variable {B : Context.{u}}

set_option genSizeOf false in
/-- The source list, successive typed lexical charts and actual model
    prefixes form one telescope. A declaration's scope after opening is
    fixed by the original checker. -/
inductive Checked (host : Host.{u}) :
    ∀ {P Q : Prefix B} {first last : Scope.{u}}, Site P.paths first → RawSignature → Site Q.paths last → Type (u+3) where
  | nil {P : Prefix B} {scope : Scope.{u}} (start : Site P.paths scope) :
      Checked host start [] start
  | sort {P Q : Prefix B} {scope last : Scope.{u}} {start : Site P.paths scope} {finish : Site Q.paths last}
      {rest : RawSignature} :
      Checked host (P := P.adjoinUniverse start.input) (bind start) rest finish →
      Checked host start (.typeUniverse :: rest) finish
  | field {P Q : Prefix B} {scope last : Scope.{u}} {start : Site P.paths scope} {finish : Site Q.paths last}
      {written : RawTerm} {rest : RawSignature} (tree : CodeDerivation host start written)
      (leaves : tree.LeafMotions) (boundary : Boundary tree.evaluate (tree.motions leaves))
      (decl : Declaration tree.evaluate (tree.motions leaves) boundary) :
      Checked host (P := SignatureNativePrefixGuardedEndpointSource.next decl)
        (SignatureNativePrefixGuardedEndpointSource.bind decl) rest finish →
      Checked host start (.decode written :: rest) finish
  | line {P Q : Prefix B} {scope last : Scope.{u}} {start : Site P.paths scope} {finish : Site Q.paths last}
      {first next : RawTerm} {rest : RawSignature} (lower : CodeDerivation host start first)
      (upper : CodeDerivation host start next) (conditions : Endpoints P (lineEnds lower.evaluate upper.evaluate)) :
      Checked host (P := lineNext conditions) (lineBind conditions) rest finish →
      Checked host start (.codeIdentity first next :: rest) finish

namespace Checked

variable {host : Host.{u}} {P Q R : Prefix B} {first middle last : Scope.{u}}
  {start : Site P.paths first} {between : Site Q.paths middle} {finish : Site R.paths last}
  {written before after : RawSignature}

/-- Forget the lexical layer into the actual mixed model telescope. -/
def models (tape : Checked host start written between) : Telescope P Q := by
  induction tape with
  | nil location => exact .endAt _
  | @sort prior _ _ _ location _ _ _ interpreted =>
    exact .sort location.input (prior.generated_supported location.generated) interpreted
  | @field prior _ _ _ location _ _ _ _ _ boundary decl _ interpreted =>
    exact .endpointGuard boundary.rule decl.naming decl.fibres
      (prior.generated_supported location.generated) decl.support interpreted
  | @line prior _ _ _ _ _ _ _ _ _ _ conditions _ interpreted =>
    exact SignatureNativeMixedCodeLineEvaluated.telescope prior conditions interpreted

theorem length (tape : Checked host start written between) : tape.models.length = written.length := by
  induction tape <;> simp [models, Telescope.length, SignatureNativeMixedCodeLineEvaluated.length] at *
  <;> assumption

/-- No new syntax or renaming is sent to the checker. It returns the
    exact scope at the end of the evaluated model telescope. -/
theorem checks (tape : Checked host start written between) :
    checkSignature host first written = some middle := by
  induction tape with
  | nil _ => rfl
  | sort _ ih => exact ih
  | field tree _ _ _ _ ih =>
    apply Option.bind_eq_some_iff.mpr
    exact ⟨_, SignatureNativePrefixGuardedEndpointSource.checks tree.evaluate, ih⟩
  | line lower upper _ _ ih =>
    apply Option.bind_eq_some_iff.mpr
    exact ⟨_, (lineHeader lower.evaluate upper.evaluate).checked, ih⟩

def append (head : Checked host start before between) (tail : Checked host between after finish) :
    Checked host start (before ++ after) finish := by
  induction head with
  | nil _ => exact tail
  | sort _ recurse => exact .sort (recurse tail)
  | field tree leaf boundary decl _ recurse => exact .field tree leaf boundary decl (recurse tail)
  | line low high conditions _ recurse => exact .line low high conditions (recurse tail)

theorem models_append (head : Checked host start before between) (tail : Checked host between after finish) :
    (head.append tail).models = head.models.append tail.models := by
  induction head with
  | nil _ => rfl
  | sort prior ih =>
    exact congrArg (Telescope.sort _ _) (ih tail)
  | field _ _ boundary decl _ ih =>
    exact congrArg (Telescope.endpointGuard boundary.rule decl.naming decl.fibres _ decl.support) (ih tail)
  | line _ _ conditions _ ih =>
    exact congrArg (SignatureNativeMixedCodeLineEvaluated.telescope _ conditions) (ih tail)

/-- Semantic installation and subsequent source checking use precisely the
    same declarations on either side of a cut in the original tape. -/
theorem append_checks (head : Checked host start before between) (tail : Checked host between after finish) :
    checkSignature host first (before ++ after) = (checkSignature host first before).bind
      (fun intermediate => checkSignature host intermediate after) := by
  rw [(head.append tail).checks, head.checks]
  exact tail.checks.symm

end Checked

end
end NatCubical.Glue.Sections.SignatureNativeCheckedMixedTelescope
