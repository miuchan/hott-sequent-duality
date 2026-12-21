import CubicalSignatureNativeDiscreteTransportComponent
import CubicalSignatureNativeCodeLineFixedFibre
import CubicalSignatureNativeNamedCodeIdentityCertificate

namespace NatCubical.Glue.Sections.SignatureNativeNamedTransportComponent

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint Model Arrow)
open SignatureNativeRawNamedCodeIdentity (Checked)
open SignatureNativeFixedCodeLineTransport (Line Move transportSpan)
open SignatureNativeCodeLineFixedFibre (fixedEnds FibreArrow installMove readMove intoFibre fromFibre install)
open SignatureNativeDiscreteTransportComponent (transportBit)
open SignatureNativeMixedCodeLineExtension (Marked)
open SignatureGraphRoofPostcomparison (render)
open SignatureSimplicialFibrantReduction (nativeRealization)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open OperationalHypercovers (Cocycle)
open RoofLocalization (Functor Inverse)
open RoofNerves

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}
  (ends : Bool → Endpoint S) (old : P.models.Obj)

private abbrev signed := SignatureNativeFixedCodeLineTransport.category (fixedEnds ends old)
private abbrev fibre := SignatureNativeCodeLineFixedFibre.fibreCategory ends old

private abbrev signedMarked {X Y : Line (fixedEnds ends old)} (f : (signed ends old).Hom X Y) :=
  SignatureNativeFixedCodeLineHypercovers.marks f

private abbrev fibreMarked {X Y : Line (fixedEnds ends old)} (f : (fibre ends old).Hom X Y) :=
  Marked P ends f.val

abbrev SignedRoofs (X Y : Line (fixedEnds ends old)) :=
  Cocycle.category (D := signed ends old) (signedMarked ends old) X Y

abbrev FibreRoofs (X Y : Line (fixedEnds ends old)) :=
  Cocycle.category (D := fibre ends old) (fibreMarked ends old) X Y

private theorem install_read {X Y : Line (fixedEnds ends old)} (f : FibreArrow X Y) :
    installMove (readMove f) = f :=
  Subtype.ext (Arrow.ext (SignatureNativePrefixUniverseModels.Arrow.ext f.property.symm rfl))

private theorem readMarked {X Y : Line (fixedEnds ends old)} (f : FibreArrow X Y) (mark : Marked P ends f.val) :
    signedMarked ends old (readMove f) :=
  (SignatureNativeCodeLineFixedFibre.installMove_marked_iff (readMove f)).mp
    ((install_read ends old f).symm ▸ mark)

def readRoofs (X Y : Line (fixedEnds ends old)) : Functor (FibreRoofs ends old X Y) (SignedRoofs ends old X Y) :=
  render (fromFibre ends old) (fibreMarked ends old) (signedMarked ends old) (readMarked ends old) X Y

def installRoofs (X Y : Line (fixedEnds ends old)) : Functor (SignedRoofs ends old X Y) (FibreRoofs ends old X Y) :=
  render (intoFibre ends old) (signedMarked ends old) (fibreMarked ends old)
    (fun f => (SignatureNativeCodeLineFixedFibre.installMove_marked_iff f).mpr) X Y

private theorem same_roof {C : PrincipalMatching.SortCategory} {mark : ∀ {X Y : C.Obj}, C.Hom X Y → Prop}
    {X Y apex : C.Obj} {firstLeft nextLeft : C.Hom apex X} {firstRight nextRight : C.Hom apex Y}
    (firstMark : mark firstLeft) (nextMark : mark nextLeft)
    (left : firstLeft = nextLeft) (right : firstRight = nextRight) :
    (⟨apex, firstLeft, firstRight, firstMark⟩ : Cocycle mark X Y) = ⟨apex, nextLeft, nextRight, nextMark⟩ := by
  cases left
  cases right
  rfl

private theorem read_install_roof {X Y : Line (fixedEnds ends old)} (roof : (FibreRoofs ends old X Y).Obj) :
    ((readRoofs ends old X Y).comp (installRoofs ends old X Y)).obj roof = roof :=
  same_roof _ roof.cover (install_read ends old roof.left) (install_read ends old roof.right)

private theorem refinement_heq {X Y : Line (fixedEnds ends old)}
    {P Q P' Q' : (FibreRoofs ends old X Y).Obj} (left : P = P') (right : Q = Q')
    {f : (FibreRoofs ends old X Y).Hom P Q} {g : (FibreRoofs ends old X Y).Hom P' Q'}
    (same : HEq f.value g.value) : HEq f g := by
  cases left
  cases right
  exact heq_of_eq (Cocycle.Refinement.ext (fibreMarked ends old) (eq_of_heq same))

theorem read_install_roofs (X Y : Line (fixedEnds ends old)) :
    (readRoofs ends old X Y).comp (installRoofs ends old X Y) = Nerve.identity _ :=
  Functor.ext_pointwise (read_install_roof ends old) (fun {first next} f =>
    refinement_heq ends old (read_install_roof ends old first) (read_install_roof ends old next)
      (heq_of_eq (install_read ends old f.value)))

private abbrev realized := nativeRealization.{u+1}

/-- The original fixed-prefix arrow category inherits contraction
through its signed presentation, using both actual roof legs. -/
def realizedFibre (X Y : Line (fixedEnds ends old))
    (contract : Inverse (realized.roofPoint (SignedRoofs ends old X Y))) :
    Inverse (realized.roofPoint (FibreRoofs ends old X Y)) :=
  realized.retractPoint contract (readRoofs ends old X Y) (installRoofs ends old X Y)
    ((read_install_roofs ends old X Y).symm ▸ .refl _)

namespace Labels

open SignatureNativeUniverseRoofs (Model)

variable {A : Context.{u}} {fixed : Bool → Model A}
  (exactEnds : fixed = SignatureNativeDiscreteTransportComponent.ends A)

def chosen (twist : Bool) : Line fixed :=
  exactEnds.symm ▸ SignatureNativeDiscreteTransportComponent.line A twist

def measure (line : Line fixed) (point : A.At 0) : Bool :=
  transportBit (transportSpan _ (exactEnds ▸ line)) point

theorem chosen_measure (twist : Bool) (point : A.At 0) :
    measure exactEnds (chosen exactEnds twist) point = twist := by
  cases exactEnds
  exact SignatureNativeDiscreteTransportComponent.line_transport twist point

def contract (twist : Bool) (Y : Line fixed)
    (agrees : ∀ point, measure exactEnds Y point = twist) :
    Inverse (realized.roofPoint (Cocycle.category (D := SignatureNativeFixedCodeLineTransport.category fixed)
      SignatureNativeFixedCodeLineHypercovers.marks (chosen exactEnds twist) Y)) := by
  cases exactEnds
  exact SignatureNativeDiscreteTransportComponent.componentRoofs twist Y agrees

theorem measure_of_roof (twist : Bool) (Y : Line fixed)
    (roof : Cocycle (D := SignatureNativeFixedCodeLineTransport.category fixed)
      SignatureNativeFixedCodeLineHypercovers.marks (chosen exactEnds twist) Y)
    (point : A.At 0) : measure exactEnds Y point = twist := by
  cases exactEnds
  exact SignatureNativeDiscreteTransportComponent.detected_of_roof twist Y roof point

end Labels

private def readAt (X : Model ends) (sameOld : X.old = old) : Line (fixedEnds ends old) :=
  sameOld ▸ SignatureNativeCodeLineFixedFibre.read ends X

private theorem readAt_install (X : Model ends) (sameOld : X.old = old) :
    install ends old (readAt ends old X sameOld) = X := by
  cases sameOld
  exact SignatureNativeCodeLineFixedFibre.install_read ends X

section Written

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {first last : RawTerm}
  (checked : Checked host site first last) (old : P.models.Obj)
  (exactEnds : fixedEnds checked.ends old = SignatureNativeDiscreteTransportComponent.ends _)

/-- The chosen model of the original checked code-identity declaration
uses its literal old model and both evaluated endpoints. -/
def writtenModel (twist : Bool) : checked.next.models.Obj :=
  install checked.ends old (Labels.chosen exactEnds twist)

theorem writtenModel_old (twist : Bool) : (writtenModel checked old exactEnds twist).old = old := rfl

/-- Read an actual checked target over the held old model, preserving
the whole native line and both checked endpoint restrictions. -/
def targetLine (target : checked.next.models.Obj) (sameOld : target.old = old) :
    Line (fixedEnds checked.ends old) :=
  readAt checked.ends old target sameOld

theorem targetLine_install (target : checked.next.models.Obj) (sameOld : target.old = old) :
    install checked.ends old (targetLine checked old target sameOld) = target :=
  readAt_install checked.ends old target sameOld

/-- Actual fixed-prefix marked roof initiality for a named written
code identity at Boolean endpoints in the detected transport
component. Both marked roof legs and all refinements lie over the
identity of the given earlier model. -/
def writtenRoofs (twist : Bool) (target : Line (fixedEnds checked.ends old))
    (agrees : ∀ point, Labels.measure exactEnds target point = twist) :
    Inverse (realized.roofPoint (FibreRoofs checked.ends old (Labels.chosen exactEnds twist) target)) :=
  realizedFibre checked.ends old _ target (Labels.contract exactEnds twist target agrees)

/-- The same statement for any original checked target whose old
model is the fixed one, with exact target readback. -/
def writtenTargetRoofs (twist : Bool) (target : checked.next.models.Obj) (sameOld : target.old = old)
    (agrees : ∀ point, Labels.measure exactEnds (targetLine checked old target sameOld) point = twist) :
    Inverse (realized.roofPoint (FibreRoofs checked.ends old (Labels.chosen exactEnds twist)
      (targetLine checked old target sameOld))) :=
  writtenRoofs checked old exactEnds twist (targetLine checked old target sameOld) agrees

/-- The component requirement is necessary already for an original
roof, with no choice of how to compare its whole lines. -/
theorem necessary (twist : Bool) (target : checked.next.models.Obj) (sameOld : target.old = old)
    (roof : (FibreRoofs checked.ends old (Labels.chosen exactEnds twist) (targetLine checked old target sameOld)).Obj)
    (point : (site.input.space old).At 0) :
    Labels.measure exactEnds (targetLine checked old target sameOld) point = twist :=
  Labels.measure_of_roof exactEnds twist (targetLine checked old target sameOld)
    ((readRoofs checked.ends old _ _).obj roof) point

end Written

end
end NatCubical.Glue.Sections.SignatureNativeNamedTransportComponent
