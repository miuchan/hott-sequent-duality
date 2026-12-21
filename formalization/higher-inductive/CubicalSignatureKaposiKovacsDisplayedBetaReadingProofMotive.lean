import CubicalSignatureKaposiKovacsDisplayedBetaReadingGeometry
import CubicalSignatureKaposiKovacsDisplayedProofMotive

namespace NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureKaposiKovacsDisplayedLocalCodes (CheckedCode)
open SignatureKaposiKovacsDisplayedSmallIdentity (LiftedMember)
open SignatureKaposiKovacsDisplayedDecodedSpine (Reading)
open SignatureKaposiKovacsDisplayedDerivedJ (relativePointedMap)
open SignatureKaposiKovacsDisplayedTermIdentity (memberBeta_replay)
open SignatureKaposiKovacsDisplayedBetaReading (fromMotive from_motive_projects from_motive_faces)
open SignatureSurface (Term)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} {P : Context.{u}} {over : Map P scope.total}
  {domainSource pointSource : RawTerm} (domain : CheckedCode host over domainSource)
  (point : LiftedMember over domain.code domain.witness host pointSource)
  {origin : Context.{u}} {code : Term origin russellUniverse.{u}} {slot : Nat}
  (branch : Branch host (opened domain point) (firstApplication slot) code)
  (conversion : host.identity.converts (proofCode domain point) branch.target)
  (companion : Branch host scope (.positiveApply (.variable slot) pointSource) code)
  (reflexivityConversion : host.identity.converts
    (SignatureKaposiKovacsDisplayedSmallIdentity.identity domain point point).code companion.target)
  (shown : ApplicationDisplay domain point branch conversion)
  (alignment : ReflexiveOperands domain point branch conversion companion reflexivityConversion)
  {methodSource : RawTerm}
  (method : LiftedMember over (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment).code
    (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment).witness host methodSource)
  (verified : Native domain point branch conversion companion reflexivityConversion alignment
    (reflexiveChecked domain point branch conversion companion reflexivityConversion shown alignment) method)

/-- Reinterpret the actual proof-dependent `Jβ` result as a decoded
operand, retaining the original motive and its chosen composition. -/
def betaFrame :=
  let found := verified.reading
  let choice := relativePointedMap domain point
  let motiveMap := relativeMotiveMap domain point branch conversion companion reflexivityConversion shown alignment method verified
  let lift := found.data.decoded.motive.over.pullbackLift choice.basedMap
  fromMotive found.data over choice motiveMap lift found.body found.converted
    (memberBeta_replay domain.checked point.reads found)
    (displayedMotive domain point branch conversion companion reflexivityConversion shown alignment method verified)

def betaReading : Reading host over (.memberBeta domainSource pointSource (motiveSource slot) methodSource) :=
  (betaFrame domain point branch conversion companion reflexivityConversion shown alignment method verified).reading

theorem beta_reading_native :
    RawTerm.elaborate host scope (.memberBeta domainSource pointSource (motiveSource slot) methodSource) =
      some (betaReading domain point branch conversion companion reflexivityConversion shown alignment method verified).lexical :=
  (betaReading domain point branch conversion companion reflexivityConversion shown alignment method verified).checked

theorem beta_reading_faces {d : Nat} (entry : P.At d) (side : Bool) :
    let frame := betaFrame domain point branch conversion companion reflexivityConversion shown alignment method verified
    let motive := totalMotive domain point branch conversion companion reflexivityConversion shown alignment method verified
    motive.total.restrict (frame.encoded.apply entry).2.value (CubeSub.close side) =
      (motive.betaLine.endpoint side).apply entry :=
  from_motive_faces _ _ _ _ _ _ _ _ _ entry side

end
end NatCubical.Glue.Sections.SignatureKaposiKovacsDisplayedProofMotive
