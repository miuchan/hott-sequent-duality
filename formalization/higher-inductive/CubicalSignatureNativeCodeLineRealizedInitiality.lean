import CubicalSignatureSimplicialRealization
import CubicalSignatureNativePrefixCodeLineEmptyRoofInitiality
import CubicalSignatureNativePrefixCodeLineSingletonRoofs
import CubicalSignatureNativePrefixCodeLineCanonicalRoofs
import CubicalSignatureNativeRealizedInitiality
import CubicalSignatureNativeLoweredRoofCompilation

namespace NatCubical.Glue.Sections.SignatureNativeCodeLineRealizedInitiality

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawType RawTerm)
open SignatureKaposiKovacsDisplayedProductRecursion (Recipe)
open SignatureLexicalTypeClosure (TypeForm)
open SignatureNativeMixedRecipeCompiler (Leaf Checked)
open SignatureNativeMixedHeadInstallation (ancestor)
open SignatureNativePrefixComputedCodeIdentitySource (endpoints)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeRawTapeCompiler (Head RepresentedLine)
open SignatureNativeCheckedMixedTelescope (lineEnds lineNext)
open SignatureNativeLoweredRoofCompilation (LineAdmission)
open SignatureNativeRealizedInitiality (HeadAdmission Outgoing)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow category forget)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureNativePrefixCodeLineEmptyRoofInitiality (EmptyEnds EmptyWhole emptyModel emptyWhole_model forgetRoofs liftRoofs)
open SignatureNativePrefixCodeLineSingletonRoofs (EndpointSingletons)
open SignatureNativePrefixCodeLineCanonicalArrows (sectionFunctor collapse)
open SignatureNativePrefixCodeLineCanonicalRoofs (section_marked collapse_marked)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureSimplicialRealization (Realization)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open OperationalHypercovers (Cocycle HypercoverSystem)
open RoofLocalization (Inverse)
open RoofNerves
open GuardedCarrierReflection.Localization (inverts)
open SignatureGraphRoofPostcomparison (render)
open SignatureMarkedRoofTargetChange (post)

universe u v w

noncomputable section

variable {T : SortCategory.{v,w}} (eval : Realization.{u+1,v,w} T)
  {B : Context.{u}} {P : Prefix B} {S : Shape P.paths} {ends : Bool → Endpoint S}

private abbrev oldRoofs (source target : P.models.Obj) := Cocycle.category (D := P.models) P.Marked source target
private abbrev signedRoofs (source target : Model ends) := Cocycle.category (D := category ends) (Marked P ends) source target

/-- A marked target comparison uses the already verified literal roof
    pullback and its all-degree comparison. -/
private def alongMarkedTarget (covers : HypercoverSystem (D := category ends) (Marked P ends))
    (source : Model ends) {first next : Model ends} (f : Arrow first next) (mark : Marked P ends f)
    (contracted : Inverse (eval.roofPoint (signedRoofs (P := P) source next))) :
    Inverse (eval.roofPoint (signedRoofs (P := P) source first)) :=
  let changed := SignatureRoofPostLocalization.ofInverse (C := category ends) (Marked P ends) source covers f
    (inverts (D := category ends) (Marked P ends) f mark)
  eval.retractPoint (C := signedRoofs (P := P) source next) (D := signedRoofs (P := P) source first)
    contracted (post (C := category ends) (Marked P ends) source f) changed.back changed.before

section Empty

variable (ends) (source : Model ends) (empty : EmptyWhole ends source)
  (prior : ∀ target : P.models.Obj, Inverse (eval.roofPoint (oldRoofs (P := P) source.old target)))

/-- An empty whole line retains the realized homotopy initiality of
    its original source. No strict contraction of earlier nerves
    is needed. -/
def emptyOutgoing (target : Model ends) :
    Inverse (eval.roofPoint (signedRoofs (P := P) source target)) :=
  eval.retractPoint (prior target.old) (forgetRoofs P ends source target)
    (liftRoofs P ends source target empty)
    (.step (Nerve.transformationHomotopy
      (SignatureNativePrefixCodeLineEmptyRoofInitiality.comparison P ends source target empty)))

variable {start : P.models.Obj}

/-- Use the actual empty realignment at the original earlier model. -/
def emptyFromEndpoints (vacant : EmptyEnds ends start)
    (earlier : ∀ target : P.models.Obj, Inverse (eval.roofPoint (oldRoofs (P := P) start target)))
    (target : Model ends) :
    Inverse (eval.roofPoint (signedRoofs (P := P) (emptyModel ends start vacant) target)) :=
  emptyOutgoing eval ends (emptyModel ends start vacant) (emptyWhole_model ends start vacant) earlier target

end Empty

section Canonical

variable (fills : ∀ X : P.models.Obj, ∀ side,
    UniformFillers (over := ((ends side).family X).family.projection) Cofibrations.original)
  (relative : ∀ side, Preserves (P := P) (ends side))
  (covers : HypercoverSystem (D := category ends) (Marked P ends))
  {start : P.models.Obj}
  (prior : ∀ target : P.models.Obj, Inverse (eval.roofPoint (oldRoofs (P := P) start target)))

private abbrev canonical (X : P.models.Obj) := SignatureNativePrefixCodeLineCanonicalTables.model X (fills X)

/-- The literal canonical table line propagates an earlier realized
    contraction using its strict roof comparison and marked collapse. -/
def canonicalOutgoing (target : Model ends) :
    Inverse (eval.roofPoint (signedRoofs (P := P) (canonical fills start) target)) := by
  let before := render (forget ends) (Marked P ends) P.Marked (fun _ mark => mark.1)
    (canonical fills start) (canonical fills target.old)
  let after := render (sectionFunctor fills) P.Marked (Marked P ends) (section_marked fills relative)
    start target.old
  let restored := eval.retractPoint (prior target.old) before after
    (.reverse (.step (Nerve.transformationHomotopy
      (SignatureNativePrefixCodeLineCanonicalRoofs.comparison fills (section_marked fills relative) start target.old))))
  exact alongMarkedTarget eval covers (canonical fills start) ((collapse fills).component target)
    (collapse_marked fills target) restored

end Canonical

section Reachable

open SignatureNativeReachableCodeLineInitiality (Fill lineFill readRoofs compareRoofs)
open SignatureNativePrefixCodeLineCanonicalTables (model)
open SignatureNativePrefixCodeLineCanonicalArrows (into)

variable {start : P.models.Obj} (source : ∀ side, Fill (ends := ends) start side)
  (relative : ∀ side, Preserves (P := P) (ends side))
  (covers : HypercoverSystem (D := category ends) (Marked P ends))
  (prior : ∀ target : P.models.Obj, Inverse (eval.roofPoint (oldRoofs (P := P) start target)))
  (targets : ∀ target : Model ends, Nonempty (Fill (ends := ends) target.old false))

/-- The target-only criterion works with realized earlier initiality
    by the same original marked roof comparisons. -/
def reachableOutgoing (target : Model ends) :
    Inverse (eval.roofPoint (signedRoofs (P := P) (model start source) target)) := by
  let filled := lineFill target (Classical.choice (targets target))
  let canonical := model target.old filled
  let restored := eval.retractPoint (prior target.old) (readRoofs (model start source) canonical)
    (SignatureNativeReachableCodeLineInitiality.liftRoofs source filled relative)
    (.reverse (.step (Nerve.transformationHomotopy (compareRoofs source filled relative))))
  let collapse := into target (P.models.id target.old) filled
  have marked := SignatureNativePrefixCodeLineCanonicalCollapse.marked target filled collapse rfl
  exact alongMarkedTarget eval covers (model start source) collapse marked restored

end Reachable

section Singleton

open SignatureNativePrefixCodeLineSingletonRoofs (line lift lift_marked collapseRoofs)

variable (ends) (fibres : EndpointSingletons P ends)
  (covers : HypercoverSystem (D := category ends) (Marked P ends))
  {start : P.models.Obj}
  (prior : ∀ target : P.models.Obj, Inverse (eval.roofPoint (oldRoofs (P := P) start target)))

/-- The actual chosen singleton line inherits realized initiality.
    Retain the complete old roof comparison and its marked target map. -/
def singletonOutgoing (target : Model ends) :
    Inverse (eval.roofPoint (signedRoofs (P := P) (line P ends fibres start) target)) := by
  let before := render (forget ends) (Marked P ends) P.Marked (fun _ mark => mark.1)
    (line P ends fibres start) (line P ends fibres target.old)
  let after := render (lift P ends fibres) P.Marked (Marked P ends) (lift_marked P ends fibres)
    start target.old
  let restored := eval.retractPoint (prior target.old) before after
    (.reverse (.step (Nerve.transformationHomotopy (collapseRoofs P ends fibres (start := start) target.old))))
  exact alongMarkedTarget eval covers (line P ends fibres start)
    ((SignatureNativePrefixCodeLineSingletonRoofs.collapse P ends fibres).component target)
    (SignatureNativePrefixCodeLineSingletonRoofs.collapse_marked P ends fibres target) restored

end Singleton

section Admission

variable {start : P.models.Obj} (ready : LineAdmission ends start)

/-- Select the same actual model as the strict installer. Only
    realized earlier initiality is used for outgoing roofs. -/
def selected : Model ends :=
  match ready with
  | .empty vacant => emptyModel ends start vacant
  | .singleton fibres => SignatureNativePrefixCodeLineSingletonRoofs.line P ends fibres start
  | .uniform fills _ => canonical fills start
  | .reachable source _ _ => SignatureNativePrefixCodeLineCanonicalTables.model start source

theorem selected_retains : (selected ready).old = start := by
  cases ready <;> rfl

def propagate (covers : HypercoverSystem (D := category ends) (Marked P ends))
    (prior : Outgoing eval P start) (target : Model ends) :
    Inverse (eval.roofPoint (signedRoofs (P := P) (selected ready) target)) := by
  cases ready with
  | empty vacant => exact emptyFromEndpoints eval ends vacant prior target
  | singleton fibres => exact singletonOutgoing eval ends fibres covers prior target
  | uniform fills relative => exact canonicalOutgoing eval fills relative covers prior target
  | reachable source relative targets => exact reachableOutgoing eval source relative covers prior targets target

end Admission

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
  {start : P.models.Obj}

/-- Give the actual represented code-line head the local realized
    admission, retaining its original lexical earlier model. -/
def representedHead (head : RepresentedLine host site first last)
    (ready : LineAdmission (lineEnds head.lower.evaluate head.upper.evaluate) start) :
    HeadAdmission eval (Head.codeLine head) start where
  field := selected ready
  retains := selected_retains ready
  propagate prior := propagate eval ready (lineNext head.conditions).hypercovers prior

/-- The named installation uses the same comparison on its actual
    signed categories and its own original chosen hypercovers. -/
def namedHead (head : SignatureNativeRawNamedCodeIdentity.Checked host site first last)
    (ready : LineAdmission head.ends start) :
    HeadAdmission eval (Head.namedCodeLine head) start where
  field := selected ready
  retains := selected_retains ready
  propagate prior := propagate eval ready head.next.hypercovers prior

/-- The simultaneous resolution uses the same line admission on its
    actual chosen joint arity and old marked model. -/
def resolvedHead (lower : SignatureNativeLocalizedDecodedPoint.Checked host site first)
    (upper : SignatureNativeLocalizedDecodedPoint.Checked host site last)
    (ready : LineAdmission (SignatureNativeResolvedCodeIdentityInstallation.ends lower upper) start) :
    HeadAdmission eval (Head.resolvedCodeLine lower upper) start where
  field := selected ready
  retains := selected_retains ready
  propagate prior := propagate eval ready (SignatureNativeResolvedCodeIdentityInstallation.next lower upper).hypercovers prior


section Lowered

variable {written : RawType} {formed : TypeForm scope.total} {recipe : Recipe host scope written formed}

/-- Look at the identity leaf selected by the actual lowered binder
    spine. Its endpoints and marks are the ones of that installed leaf. -/
def LoweredTest (start : P.models.Obj) : Leaf host P recipe site → Type (u+1)
  | .universe _ => PEmpty
  | .decoded _ _ => PEmpty
  | .identity header data => LineAdmission (endpoints _ header data.lower data.upper) start
  | .namedIdentity _ data => LineAdmission data.ends start

private def lowerLeaf (leaf : Leaf host P recipe site) (ready : LoweredTest start leaf) :
    Σ field : leaf.next.models.Obj, PLift ((ancestor leaf).functor.obj field = start) ×
      (Outgoing eval P start → Outgoing eval leaf.next field) := by
  cases leaf with
  | «universe» => exact ready.elim
  | decoded => exact ready.elim
  | identity _ data =>
    exact ⟨selected ready, ⟨selected_retains ready⟩,
      fun prior => propagate eval ready (SignatureNativeMixedCodeLineEvaluated.adjoin P data.operations).hypercovers prior⟩
  | namedIdentity _ data => exact ⟨selected ready, ⟨selected_retains ready⟩, fun prior => propagate eval ready data.next.hypercovers prior⟩

/-- The actual lowered line head carries the same realized initiality
    through its written binder opening. -/
def loweredHead (head : Checked (host := host) site written) (ready : LoweredTest start head.result.leaf) :
    HeadAdmission eval (Head.lowered head) start :=
  let found := lowerLeaf eval head.result.leaf ready
  ⟨found.1, found.2.1.down, found.2.2⟩

end Lowered


end
end NatCubical.Glue.Sections.SignatureNativeCodeLineRealizedInitiality
