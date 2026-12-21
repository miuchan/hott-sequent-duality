import CubicalSignatureNativePrefixProductSpineSections
import CubicalSignatureNativeCheckedMixedTelescope

namespace NatCubical.Glue.Sections.SignatureNativeCheckedProductSpineHead

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Scope Host RawType RawTerm RawSignature checkSignature)
open SignatureLexicalTypeClosure (TypeForm TypeAt)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureKaposiKovacsTerminalSpines (Section)
open SignatureKaposiKovacsLargeGuardedFields (Graph)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeMixedTelescope (Telescope)
open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativeMixedRecipeCompiler (Opening Positive)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration next weakenSite freshValue)
open SignatureNativePrefixDecodedMemberSites (lexicalDisplay)
open SignatureNativePrefixProductBinderSections (boundSite boundSite_old boundSite_fresh checked_head fresh_reads)
open SignatureNativePrefixProductSpineSections (curryGraph applyGraph apply_curry depth_with_terminal)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

universe u

noncomputable section

variable {B : Context.{u}} {old : Prefix B} {host : Host.{u}}
  {scope lastScope : Scope.{u}} {written : RawType} {formed : TypeForm scope.total}
  {recipe : Recipe host scope written formed} {site : Site old.paths scope}
  {bodySource : RawTerm} {atLast : Site old.paths lastScope}
  {body : Meaning host atLast bodySource} {motion : Motions body.endpoint}
  {boundary : Boundary body motion} (selected : Declaration body motion boundary)
  (steps : Opening host old recipe site (Recipe.decoded body.checked) atLast)

abbrev earlier := weakenSite selected site

/-- The actual guarded terminal value at the original final argument,
    in the exact source-decoded lexical chart. -/
def terminalGraph (X : (next selected).models.Obj) :
    Graph (.decoded body.code) (atLast.chart X.old) where
  value := X.value.thenMap (lexicalDisplay body X.old).value
  over := Map.equal_of_apply_eq fun point =>
    ((lexicalDisplay body X.old).over (X.value.apply point)).trans
      (congrArg (atLast.chart X.old).apply (congrArg (fun map => map.apply point) X.over))

/-- One chosen terminal cell determines a function at the source head
    by abstracting every binder of the original opening. -/
def chosenHead (X : (next selected).models.Obj) : Graph formed (site.chart X.old) :=
  curryGraph steps X.old (terminalGraph selected X)

/-- The complete original formation, including every product binder,
    occupies one lexical slot in the extended prefix. -/
def bind : Site (next selected).paths (scope.bind formed) :=
  boundSite (earlier (site := site) selected) (chosenHead selected steps)

/-- The original fresh slot, read at its actual installed chart rather
    than through an independently provided function. -/
def boundGraph (X : (next selected).models.Obj) : Graph formed (site.chart X.old) where
  value := ((bind selected steps).chart X).thenMap (Section.fresh (original := scope) formed).term.name
  over :=
    (congrArg (fun map => map.thenMap formed.formed.projection)
      (boundSite_fresh (earlier (site := site) selected) (chosenHead selected steps) X)).trans
      (chosenHead selected steps X).over

theorem boundGraph_exact (X : (next selected).models.Obj) :
    boundGraph selected steps X = chosenHead selected steps X :=
  Graph.ext (boundSite_fresh (earlier (site := site) selected) (chosenHead selected steps) X)

/-- Run the original positive/external applications of the genuinely
    bound fresh function at all of its opened arguments. -/
theorem bound_terminates (X : (next selected).models.Obj) :
    applyGraph steps X.old (boundGraph selected steps X) = terminalGraph selected X :=
  (congrArg (applyGraph steps X.old) (boundGraph_exact selected steps X)).trans
    (apply_curry steps X.old (terminalGraph selected X))

/-- The decoded leaf is precisely the only model-level extension. -/
def modelHead : Telescope old (next selected) :=
  .endpointGuard boundary.rule selected.naming selected.fibres (old.generated_supported atLast.generated)
    selected.support (.endAt _)

theorem modelHead_length : (modelHead selected).length = 1 := rfl

theorem depth_exact : steps.depth = Opening.binderCount written :=
  depth_with_terminal steps

/-- The literal result of opening and applying the fresh product. -/
abbrev resultMap (X : (next selected).models.Obj) :=
  (applyGraph steps X.old (boundGraph selected steps X)).value

theorem resultMap_exact (X : (next selected).models.Obj) :
    resultMap selected steps X = X.value.thenMap (lexicalDisplay body X.old).value :=
  congrArg Graph.value (bound_terminates selected steps X)

/-- Reading the fully applied bound function commutes with every strict
    arrow on the actual carried positive and external arguments. -/
theorem resultMap_natural {X Y : (next selected).models.Obj} (f : (next selected).models.Hom X Y) :
    (atLast.input.change f.old).thenMap (resultMap selected steps Y) =
      (X.value.thenMap (body.endpoint.change f.old).value).thenMap (lexicalDisplay body Y.old).value :=
  (congrArg (atLast.input.change f.old).thenMap (resultMap_exact selected steps Y)).trans
    (congrArg (fun map => map.thenMap (lexicalDisplay body Y.old).value) f.preserves.symm)

/-- The readback through the whole nested spine observes the same
    whole motion as the one installed terminal value. -/
theorem resultMap_motion {X Y : (next selected).models.Obj} (f : (next selected).models.Hom X Y) :
    (atLast.input.motion f.old).thenMap (applyPaths (resultMap selected steps Y)) =
      ((((next selected).paths f).apex.value).thenMap (motion.value f.old)).thenMap
        (applyPaths (lexicalDisplay body Y.old).value) :=
  (congrArg (fun map => (atLast.input.motion f.old).thenMap (applyPaths map))
    (resultMap_exact selected steps Y)).trans
      (congrArg (fun map => map.thenMap (applyPaths (lexicalDisplay body Y.old).value))
        ((freshValue selected).preserves f).symm)

section Tail

variable {terminal : Prefix B} {endScope : Scope.{u}} {destination : Site terminal.paths endScope}
  {rest : RawSignature} (tail : Checked host (bind selected steps) rest destination)

def models : Telescope old terminal := (modelHead selected).append tail.models

theorem models_length : (models selected steps tail).length = (written :: rest).length := by
  change tail.models.length + 1 = rest.length + 1
  rw [tail.length]

include tail in
/-- The checked telescope suffix begins at exactly the scope returned
    by the original checker after the entire product head. -/
theorem replay : checkSignature host scope (written :: rest) = some endScope :=
  (checked_head recipe.derives rest).trans tail.checks

end Tail
end
end NatCubical.Glue.Sections.SignatureNativeCheckedProductSpineHead
