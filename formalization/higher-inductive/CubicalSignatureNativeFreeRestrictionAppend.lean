import CubicalSignatureNativeExternalSortRestriction

namespace NatCubical.Glue.Sections

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawSignature)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedRecipeCompiler (Leaf)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixRestrictions (Restriction ofTelescope)
open SignatureNativeRawTapeCompiler (Head Tape Result Resolver compile compile_append)

universe u

noncomputable section

variable {B : Context.{u}} {P Q R : Prefix B} {host : Host.{u}}

namespace SignatureNativePrefixRestrictions

/-- Restrict a concatenated model telescope by restricting its later
declarations and then its earlier declarations. -/
theorem ofTelescope_append_functor (first : Telescope P Q) (later : Telescope Q R) :
    (ofTelescope (first.append later)).functor = (ofTelescope later).functor.comp (ofTelescope first).functor := by
  induction first <;> simp only [Telescope.append, ofTelescope, Restriction.thenDo, *] <;> try rfl
  case codeLine old _ _ ends checked tail recurse =>
    exact congrArg (fun f => f.comp (codeLine ends checked.unitEnds _
      (SignatureNativeMixedCodeLineExtension.literalCones old ends checked)).functor) (recurse later)

end SignatureNativePrefixRestrictions

namespace SignatureNativeRawTapeCompiler

variable {scope middle final : Scope.{u}} {site : Site P.paths scope} {after : Site Q.paths middle} {finish : Site R.paths final}

private theorem leaf_prepend_append {written : RawType} {formed : TypeForm scope.total}
    {recipe : Recipe host scope written formed} (leaf : Leaf host P recipe site)
    (first : Telescope leaf.next Q) (later : Telescope Q R) :
    leaf.prepend (first.append later) = (leaf.prepend first).append later := by
  cases leaf <;> rfl

theorem Head.prepend_append {written : RawType} (head : Head host site written)
    (first : Telescope head.next Q) (later : Telescope Q R) :
    head.prepend (first.append later) = (head.prepend first).append later := by
  cases head with
  | «universe» => rfl
  | lowered checked => exact leaf_prepend_append checked.result.leaf first later
  | represented _ => rfl
  | resolvedEndpoint _ => rfl
  | codeLine _ => rfl
  | namedCodeLine _ => rfl
  | resolvedCodeLine _ _ => rfl

/-- Concatenation of actual source tapes installs the concatenation
of their original model telescopes. -/
theorem Tape.models_append {written suffix : RawSignature} (first : Tape host site written after)
    (later : Tape host after suffix finish) : (first.append later).models = first.models.append later.models := by
  induction first with
  | nil _ => rfl
  | cons head first recurse =>
    change head.prepend (first.append later).models = (head.prepend first.models).append later.models
    rw [recurse, head.prepend_append]

end SignatureNativeRawTapeCompiler

namespace SignatureNativeExternalSortRestriction.FreeRestriction

/-- Compose marked free extensions along the literal concatenation
of the installed model telescopes. -/
def append {first : Telescope P Q} {later : Telescope Q R} (left : FreeRestriction first) (right : FreeRestriction later) :
    FreeRestriction (first.append later) where
  extend := left.extend.comp right.extend
  adjunction := (SignatureNativePrefixRestrictions.ofTelescope_append_functor first later).symm ▸
    left.adjunction.compose right.adjunction
  extendMarked mark := right.extendMarked (left.extendMarked mark)
  restrictMarked mark := by
    rw [SignatureNativePrefixRestrictions.ofTelescope_append_functor]
    exact left.restrictMarked (right.restrictMarked mark)

variable {scope middle final : Scope.{u}} {site : Site P.paths scope} {after : Site Q.paths middle} {finish : Site R.paths final}
variable {written suffix : RawSignature}

/-- Compose the adjunctions of two actual source tapes, with no change to
their lexical scopes or any of the original marked classes. -/
def appendTape {first : Tape host site written after} {later : Tape host after suffix finish}
    (left : FreeRestriction first.models) (right : FreeRestriction later.models) :
    FreeRestriction (first.append later).models :=
  (first.models_append later).symm ▸ left.append right

/-- A compilation result together with its strict marked free extension
relative to the original prefix. -/
structure Compiled (resolver : Resolver B host) {P : Prefix B} {scope : Scope.{u}} {site : Site P.paths scope}
    (state : resolver.State site) (written : RawSignature) where
  result : Result resolver site written
  accepted : compile resolver site state written = some result
  free : FreeRestriction result.tape.models

def Compiled.append {resolver : Resolver B host} {state : resolver.State site}
    (left : Compiled resolver state written) (right : Compiled resolver left.result.state suffix) :
    Compiled resolver state (written ++ suffix) :=
  ⟨⟨right.result.finalPrefix, right.result.finalScope, right.result.finalSite,
      left.result.tape.append right.result.tape, right.result.state⟩,
    compile_append resolver state left.accepted right.accepted, left.free.appendTape right.free⟩

end SignatureNativeExternalSortRestriction.FreeRestriction

end
end NatCubical.Glue.Sections
