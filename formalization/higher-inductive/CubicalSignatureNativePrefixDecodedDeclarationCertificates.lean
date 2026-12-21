import CubicalSignatureNativeCheckedMixedTelescope
import CubicalSignatureNativePrefixCodeLineEndpointReindex
import CubicalSignatureNativePrefixEndpointNamingSubstitution
import CubicalSignatureNativePrefixCodeLineTerminal

namespace NatCubical.Glue.Sections.SignatureNativePrefixDecodedDeclarationCertificates

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm checkSignature)
open SignatureKaposiKovacsDisplayedLocalCodes (ScopeWeakening)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixTermExpressions (Substitution)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning product)
open SignatureNativePrefixExternalPiMotions (productMotions)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixEndpointPathNames (Request Naming ofExactPaths)
open SignatureNativePrefixEndpointMotionSubstitution (reindexMotions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixCodeLineEndpointReindex (reindexSupport)
open SignatureNativePrefixCodeLineTerminal (unit_reindex)
open SignatureNativePrefixGuardedEndpointSource (Boundary Declaration unitTerminal)
open SignatureNativePrefixCodeDerivation (CodeDerivation PositiveStep freshMotions retainedMotions shiftedMotions)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshUniverse freshUniverse_endpoint freshUniverse_paths retainUniverse retainUniverse_endpoint shiftVariable
    shiftVariable_endpoint along_endpoint)
open SignatureNativePointedRoofs (unitFamily)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B}

/-- A represented result family admits whole path names and the chosen native
    matching pullbacks. Its family over the actual terminal model is unit. -/
structure Certificate {S : Shape P.paths} (entry : Endpoint S) (motion : Motions entry) where
  naming : Naming entry motion
  support : EndpointSupport P entry
  terminal : entry.family P.terminal.obj = unitFamily (S.space P.terminal.obj)

namespace Certificate

variable {S : Shape P.paths} {entry : Endpoint S} {motion : Motions entry} (cert : Certificate (P := P) entry motion)

def changeEndpoint {next : Endpoint S} (same : entry = next) :
    Certificate (P := P) next (same ▸ motion) := by
  cases same
  exact cert

variable {A : Shape P.paths} (sub : Morphism A S)
  (input : P.Supported A) (output : P.Supported S)

/-- The interpreted pullback along the actual lexical substitution inherits full
    naming, matching support and the terminal display. -/
def reindex :
    Certificate (P := P) (SignatureNativePrefixCodeLineEndpointSubstitution.reindex entry sub)
      (reindexMotions entry sub motion) where
  naming := SignatureNativePrefixEndpointNamingSubstitution.naming entry sub motion cert.naming
  support := reindexSupport sub entry input output cert.support
  terminal := by
    change (entry.family P.terminal.obj).reindex (sub.map P.terminal.obj) = _
    rw [cert.terminal, unit_reindex]

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}
  {code : Meaning host site written} {moves : Motions code.endpoint}

/-- Once a family has been certified, any checked boundary over that family
    yields the actual declaration certificate. -/
def declaration (cert : Certificate (P := P) code.endpoint moves) (boundary : Boundary code moves) :
    Declaration code moves boundary :=
  ⟨cert.naming, unitTerminal boundary cert.terminal, cert.support⟩

end Certificate

section Variables

variable (host : Host.{u}) {scope : Scope.{u}} (site : Site P.paths scope)

private def freshSupport :
    EndpointSupport (P.adjoinUniverse site.input) (freshUniverse host site).endpoint :=
  (freshUniverse_endpoint host site).symm ▸
    (P.universe_total_supported (P.generated_supported site.generated))

private theorem freshTerminal :
    (freshUniverse host site).endpoint.family (P.adjoinUniverse site.input).terminal.obj =
      unitFamily ((SignatureNativePrefixUniverseSource.bind site).input.space (P.adjoinUniverse site.input).terminal.obj) :=
  congrArg (fun E => E.family (P.adjoinUniverse site.input).terminal.obj) (freshUniverse_endpoint host site)

/-- The first universe variable refers to the actual newly chosen native
    family, so its certificate needs no independent interpretation. -/
def fresh : Certificate (P := P.adjoinUniverse site.input) (freshUniverse host site).endpoint
    (freshMotions host site) :=
  ⟨ofExactPaths _ (freshUniverse_paths host site), freshSupport host site, freshTerminal host site⟩

variable {host site} {slot : Nat} (older : Meaning host site (.variable slot))
  {motion : Motions older.endpoint} (cert : Certificate (P := P) older.endpoint motion)

private abbrev forgotten : Endpoint (SignatureNativePrefixUniverseSource.bind site).input where
  family X := older.endpoint.family X.old
  change f := older.endpoint.change f.old
  map_id X := older.endpoint.map_id X.old
  map_comp f g := older.endpoint.map_comp f.old g.old

private def priorRequest {X Y : (P.adjoinUniverse site.input).models.Obj}
    (f : (P.adjoinUniverse site.input).models.Hom X Y) {A : Context.{u}}
    (request : Request (forgotten older) f A) : Request older.endpoint f.old A :=
  ⟨request.base, request.cap, request.full, request.cap_over, request.full_over, request.starts⟩

private def retainCanonical :
    Certificate (P := P.adjoinUniverse site.input) (forgotten older)
      ⟨fun f => motion.value f.old, fun f => motion.projects f.old, fun f => motion.lower f.old,
        fun f => motion.upper f.old, fun f => motion.graph f.old⟩ where
  naming := {
    value {_ _} f {_} request := cert.naming.value f.old (priorRequest older f request)
    atBase {_ _} f {_} request := cert.naming.atBase f.old (priorRequest older f request)
    atCap {_ _} f {_} request := cert.naming.atCap f.old (priorRequest older f request)
    atFull {_ _} f {_} request := cert.naming.atFull f.old (priorRequest older f request)
    ext f := cert.naming.ext f.old }
  support a b fib := cert.support a.old b.old fib.1
  terminal := cert.terminal

/-- The prior result family and the chosen matching cone both survive the
    actual forgetful map of a later universe introduction. -/
def retain :
    Certificate (P := P.adjoinUniverse site.input) (retainUniverse older).endpoint (retainedMotions older motion) :=
  (retainCanonical older cert).changeEndpoint (retainUniverse_endpoint older).symm

variable {target : Scope.{u}} {prior : Site P.paths target} (sub : Substitution site prior)
  (body : Meaning host prior (.variable slot)) (weakening : ScopeWeakening target scope) (over : weakening.map = sub.lexical)
  {motion : Motions body.endpoint} (named : Certificate (P := P) body.endpoint motion)

/-- Certificates follow the actual shifted variable, with the original
    interpretation pulled along its evaluated substitution. -/
def shift :
    Certificate (P := P) (shiftVariable sub slot body weakening over).endpoint
      (shiftedMotions sub body weakening over motion) :=
  (named.reindex sub.arity (P.generated_supported site.generated) (P.generated_supported prior.generated)).changeEndpoint
    (shiftVariable_endpoint sub slot body weakening over).symm

end Variables

section Positive

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {function argument source : RawTerm}

def positive (step : PositiveStep host site function argument source) (body : Meaning host step.binder source)
    {moves : Motions body.endpoint} (cert : Certificate (P := P) body.endpoint moves) :
    Certificate (P := P) (step.interpret body).endpoint (step.motions body moves) :=
  (cert.reindex step.substitution.arity (P.generated_supported site.generated)
    (P.generated_supported step.binder.generated)).changeEndpoint
    ((step.body body).apply_endpoint step.operand step.picked step.index).symm

def decodedPositive (step : SignatureNativePrefixDecodedPositiveStep.Step host site function argument source)
    (body : Meaning host step.binder source) {moves : Motions body.endpoint}
    (cert : Certificate (P := P) body.endpoint moves) :
    Certificate (P := P) (step.interpret body).endpoint (step.motions body moves) :=
  (cert.reindex step.substitution.arity (P.generated_supported site.generated)
    (P.generated_supported step.binder.generated)).changeEndpoint
    (along_endpoint body step.substitution (step.interpret body).checked (step.name body)).symm

end Positive

section Recursive

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {source : RawTerm}

/-- Primitive certificates are needed for opaque interpreted leaves and for
    external products whose comparison data have not been derived. Fresh
    universe reads and all selected substitutions impose no further inputs. -/
def Requirements (tree : CodeDerivation host site source) : tree.LeafMotions → Type (u+2) := by
  induction tree with
  | @known prior _ _ _ meaning =>
    exact fun moves => Certificate (P := prior) meaning.endpoint moves
  | fresh _ =>
    exact fun _ => PUnit
  | retainUniverse _ ih =>
    exact ih
  | shift _ _ _ _ ih =>
    exact ih
  | positive _ _ ih =>
    exact ih
  | decodedPositive _ _ ih =>
    exact ih
  | @externalProduct prior _ _ _ _ _ lookup body _ =>
    exact fun leaves => Certificate (P := prior) (product lookup body.evaluate).endpoint
      (productMotions lookup body.evaluate (body.motions leaves))

/-- Certify the actual motion computed by the checked code derivation,
    reusing the same opened sites and arguments as its lexical evaluator. -/
def synthesize (tree : CodeDerivation host site source) (leaves : tree.LeafMotions)
    (requirements : Requirements tree leaves) :
    Certificate (P := P) tree.evaluate.endpoint (tree.motions leaves) := by
  induction tree with
  | known _ => exact requirements
  | fresh opening => exact fresh host opening
  | retainUniverse older ih => exact retain older.evaluate (ih leaves requirements)
  | shift sub weakening over older ih => exact shift sub older.evaluate weakening over (ih leaves requirements)
  | positive step body ih => exact positive step body.evaluate (ih leaves requirements)
  | decodedPositive step body ih => exact decodedPositive step body.evaluate (ih leaves requirements)
  | externalProduct _ _ _ => exact requirements

/-- A checked decoded declaration consumes only the remaining primitive
    requirements and its original boundary, even after nested positive cuts. -/
def declaration (tree : CodeDerivation host site source) (leaves : tree.LeafMotions)
    (requirements : Requirements tree leaves)
    (boundary : Boundary tree.evaluate (tree.motions leaves)) :
    Declaration tree.evaluate (tree.motions leaves) boundary :=
  (synthesize tree leaves requirements).declaration boundary

end Recursive

section InterpretedExample

open SignatureNativeCheckedMixedTelescope (Checked)
open SignatureNativePrefixGuardedEndpointSource (bind finish)

variable (host : Host.{u}) {scope : Scope.{u}} (site : Site P.paths scope)

private abbrev first := CodeDerivation.fresh (host := host) (P := P) site
private abbrev earlier := (first host site).retainUniverse
private abbrev laterPrefix := (P.adjoinUniverse site.input).adjoinUniverse
  (SignatureNativePrefixUniverseSource.bind site).input
private abbrev laterSite := SignatureNativePrefixUniverseSource.bind (SignatureNativePrefixUniverseSource.bind site)
private abbrev motion := (earlier host site).motions PUnit.unit
private abbrev emptyFace := Boundary.unconstrained (old := laterPrefix site) (site := laterSite site)
  (earlier host site).evaluate (motion host site)

/-- The point's declared result is the earlier of two actual universe fields.
    Its semantic certificate is computed from that retained lexical read. -/
def earlierPoint :=
  declaration (earlier host site) PUnit.unit PUnit.unit (emptyFace host site)

/-- Interpret both universe introductions and the written decoded
    declaration in their actual varying native model categories. -/
def twoUniversesAndPoint :
    Checked host site [.typeUniverse, .typeUniverse, .decode (.variable 1)] (bind (earlierPoint host site)) :=
  .sort (.sort (.field (earlier host site) PUnit.unit (emptyFace host site) (earlierPoint host site) (.nil _)))

theorem twoUniversesAndPoint_checks :
    checkSignature host scope [.typeUniverse, .typeUniverse, .decode (.variable 1)] =
      some (finish (old := laterPrefix site) (site := laterSite site) (earlier host site).evaluate) :=
  (twoUniversesAndPoint host site).checks

end InterpretedExample

end
end NatCubical.Glue.Sections.SignatureNativePrefixDecodedDeclarationCertificates
