import CubicalSignatureNativePrefixBasedMotiveSite
import CubicalSignatureNativePrefixEndpointTotals
import CubicalSignatureNativePrefixFillerMotiveBaseChange
import CubicalSignatureNativePrefixResolvedBeta
import CubicalSignatureNativePrefixMemberJSource
import CubicalSignatureNativePrefixInfinitaryCodeSemantics

namespace NatCubical.Glue.Sections.SignatureNativePrefixResolvedMemberJ

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixSourceIdentity (CodeRead Endpoint)
open SignatureNativePrefixExpressions (Morphism)
open SignatureNativePrefixBasedMotiveSite (arity prior refl binder opened chart chart_reflexivity chart_contraction)
open SignatureNativePrefixBasedContext (contraction)
open SignatureNativePrefixEndpointTotals (Motions total projection)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)
open SignatureKaposiKovacsDisplayedTermIdentity (BasedRead)
open SignatureKaposiKovacsDisplayedUniverse (liftMap)
open SignatureNativePrefixArityLimits (endpointMorphism)
open SignatureNativePrefixFillerArities (fillers whole upper)
open SignatureNativePrefixFillerMotiveBaseChange (selected selectedBox)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope}
  {source term motiveSource methodSource : RawTerm} (read : CodeRead host site source) (start : Endpoint read term)
  (chosen : BasedRead host scope (binder read start) motiveSource methodSource)
  (meaning : Meaning host (opened read start) motiveSource) (motion : Motions meaning.endpoint)

abbrev motiveTotal := total meaning.endpoint motion

abbrev over := projection meaning.endpoint motion

private abbrev trace := contraction (SignatureNativePrefixExpressions.projection P.paths) read.index start.value
  (SignatureNativePrefixBasedMotiveSite.start_index read start)

variable (X : P.models.Obj)

private theorem same_code : chosen.data.code = meaning.code.name :=
  chosen.code_exact.trans (congrArg SignatureSurface.Term.name (Option.some.inj (chosen.codeAt.symm.trans meaning.checked)))

theorem same_family : chosen.data.family.reindex (chart read start X) = meaning.endpoint.family X :=
  (Russell.decodeFibrant_reindex _ _).trans
    ((congrArg (fun code => Russell.decodeFibrant ((chart read start X).thenMap code)) (same_code read start chosen meaning)).trans
      (meaning.decodes X).symm)

/-- The actual Cartesian payload read into the lexical kernel motive. -/
def readMotive : FamilyMap (meaning.endpoint.family X).family.projection chosen.data.family.family.projection
    (chart read start X) :=
  chosen.data.family.family.realizedMap (chart read start X) (congrArg Fibrant.family (same_family read start chosen meaning X))

private abbrev readerLift := chosen.data.family.family.realizedLift (chart read start X)
  (congrArg Fibrant.family (same_family read start chosen meaning X))

private theorem direct_preserves {A D : Context.{u}} (F : Fibrant.{u+1,u} D) (g : Map A D)
    {G : Fibrant.{u+1,u} A} (same : F.reindex g = G) :
    (F.family.realizedMap g (congrArg Fibrant.family same)).Preserves G.kan F.kan := by
  cases same
  exact (F.family.reindexLift g).liftKan_preserves F.kan

theorem readMotive_preserves : (readMotive read start chosen meaning X).Preserves
    (meaning.endpoint.family X).kan chosen.data.family.kan :=
  direct_preserves chosen.data.family (chart read start X) (same_family read start chosen meaning X)

private abbrev lexicalMethod := (site.chart X).thenMap chosen.data.method

private theorem method_fits {d : Nat} (point : (site.input.space X).At d) :
    chosen.data.family.family.projection.apply ((lexicalMethod read start chosen X).apply point) =
      (chart read start X).apply (((refl read start).map X).apply point) :=
  (chosen.data.method_at ((site.chart X).apply point)).trans
    (congrArg (fun map => map.apply point) (chart_reflexivity read start X)).symm

/-- The prepared method determines a unique value in the actual decoded
    motive over the interpreted reflexive argument at every model. -/
def methodAt : Map (site.input.space X) (meaning.endpoint.family X).family.total :=
  liftMap (readerLift read start chosen meaning X) ((refl read start).map X) (lexicalMethod read start chosen X)
    (method_fits read start chosen X)

theorem methodAt_index : (methodAt read start chosen meaning X).thenMap (meaning.endpoint.family X).family.projection =
    (refl read start).map X :=
  Map.equal_of_apply_eq fun point =>
    (readerLift read start chosen meaning X).lift_parameter _ _ (method_fits read start chosen X point)

theorem methodAt_read : (methodAt read start chosen meaning X).thenMap (readMotive read start chosen meaning X).value =
    lexicalMethod read start chosen X :=
  Map.equal_of_apply_eq fun point =>
    (readerLift read start chosen meaning X).lift_value _ _ (method_fits read start chosen X point)

/-- The remaining coherence is on the two model motions of this forced
    method map. Its lexical source, fibre and payload are already fixed. -/
structure MethodMotion where
  natural : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (methodAt read start chosen meaning X).thenMap ((motiveTotal read start meaning motion).change f) =
      (site.input.change f).thenMap (methodAt read start chosen meaning Y)
  whole : ∀ {X Y : P.models.Obj} (f : P.models.Hom X Y),
    (methodAt read start chosen meaning (P.paths f).apex).thenMap ((motiveTotal read start meaning motion).motion f) =
      (site.input.motion f).thenMap (BrownMappingPaths.applyPaths (methodAt read start chosen meaning Y))

variable (laws : MethodMotion read start chosen meaning motion)

def method : Morphism site.input (motiveTotal read start meaning motion) :=
  ⟨methodAt read start chosen meaning, laws.natural, laws.whole⟩

theorem method_index :
    (method read start chosen meaning motion laws).thenMap (over read start meaning motion) = refl read start :=
  Morphism.ext (funext (methodAt_index read start chosen meaning))

private abbrev cap := (prior read start).thenMap (method read start chosen meaning motion laws)

private theorem starts : (cap read start chosen meaning motion laws).thenMap (over read start meaning motion) =
    (trace read start).thenMap (endpointMorphism (arity read start) false) :=
  (congrArg (prior read start).thenMap (method_index read start chosen meaning motion laws)).trans
    (SignatureNativePrefixBasedContext.contraction_false (SignatureNativePrefixExpressions.projection P.paths)
      read.index start.value (SignatureNativePrefixBasedMotiveSite.start_index read start)).symm

/-- Resolve the entire interpreted contraction over the original opened
    motive. The whole filler and J value are now evaluated expressions. -/
abbrev resolved := fillers (over read start meaning motion) (cap read start chosen meaning motion laws)
    (trace read start) (starts read start chosen meaning motion laws)

abbrev jValue := upper (over read start meaning motion) (cap read start chosen meaning motion laws)
    (trace read start) (starts read start chosen meaning motion laws)

abbrev wholeFiller := whole (over read start meaning motion) (cap read start chosen meaning motion laws)
    (trace read start) (starts read start chosen meaning motion laws)

abbrev beta := SignatureNativePrefixResolvedBeta.beta (over read start meaning motion) (refl read start)
  (method read start chosen meaning motion laws) (method_index read start chosen meaning motion laws)

def selectedAt : Map ((arity read start).space X) ((resolved read start chosen meaning motion laws).space X) :=
  selected (over read start meaning motion) (cap read start chosen meaning motion laws)
    (trace read start) (starts read start chosen meaning motion laws) X (meaning.endpoint.family X).kan

private theorem box_reads {d : Nat} (point : ((arity read start).space X).At d) :
    (readMotive read start chosen meaning X).mapBox (selectedBox (over read start meaning motion)
      (cap read start chosen meaning motion laws) (trace read start) (starts read start chosen meaning motion laws) X point) =
        chosen.data.decoded.motive.box ((chart read start X).apply point) := by
  apply Box.ext_components
  · exact chart_contraction read start X point
  · rfl
  · exact congrArg (fun map => map.apply (((prior read start).map X).apply point)) (methodAt_read read start chosen meaning X)
  · intro e sub _ visible
    exact (Extent.empty_elim visible).elim

/-- The original chosen Kan computation at a fixed model maps to the
    complete original lexical kernel fill at the very same argument. -/
theorem selected_whole {d : Nat} (point : ((arity read start).space X).At d) :
    (readMotive read start chosen meaning X).value.apply
      (((wholeFiller read start chosen meaning motion laws).map X).apply
        ((selectedAt read start chosen meaning motion X laws).apply point)) =
        chosen.data.decoded.motive.filler ((chart read start X).apply point) := by
  let box := selectedBox (over read start meaning motion) (cap read start chosen meaning motion laws)
    (trace read start) (starts read start chosen meaning motion laws) X point
  have preserves : (readMotive read start chosen meaning X).Preserves
      (meaning.endpoint.family X).kan chosen.data.family.kan :=
    readMotive_preserves read start chosen meaning X
  exact (FamilyMap.Preserves.filling (readMotive read start chosen meaning X) preserves
    (fun _ => ⟨.literal 0 false, rfl⟩) box (Extent.empty_allowed d)).trans
    (chosen.data.family.kan.cchmFilling.fill_equal (box_reads read start chosen meaning motion X laws point) _ _)

theorem selected_j {d : Nat} (point : ((arity read start).space X).At d) :
    (readMotive read start chosen meaning X).value.apply
      (((jValue read start chosen meaning motion laws).map X).apply
        ((selectedAt read start chosen meaning motion X laws).apply point)) =
        chosen.data.decoded.motive.eliminate ((chart read start X).apply point) := by
  let line := ((wholeFiller read start chosen meaning motion laws).map X).apply
    ((selectedAt read start chosen meaning motion X laws).apply point)
  exact (((readMotive read start chosen meaning X).value.natural line (BoundSides.CubeSub.close true)).symm.trans
    (congrArg (fun cube => chosen.data.family.family.total.restrict cube (BoundSides.CubeSub.close true))
      (selected_whole read start chosen meaning motion X laws point))).trans
        (chosen.data.family.kan.cchmFilling.upper (chosen.data.decoded.motive.box ((chart read start X).apply point))
          (Extent.empty_allowed d))

/-- Reversing the selected fill at the actual reflexive argument reads
    the complete original lexical beta line, including both signs. -/
theorem selected_beta {d : Nat} (point : (site.input.space X).At d) :
    (readMotive read start chosen meaning X).value.apply
      ((motiveTotal read start meaning motion).space X |>.restrict
        (((wholeFiller read start chosen meaning motion laws).map X).apply
          ((selectedAt read start chosen meaning motion X laws).apply (((refl read start).map X).apply point)))
        (reverseLineSub d)) =
      chosen.data.decoded.motive.beta ((site.chart X).apply point) := by
  let atRefl := ((refl read start).map X).apply point
  let line := ((wholeFiller read start chosen meaning motion laws).map X).apply
    ((selectedAt read start chosen meaning motion X laws).apply atRefl)
  have chartRefl : (chart read start X).apply atRefl = (binder read start).refl.apply ((site.chart X).apply point) :=
    congrArg (fun map => map.apply point) (chart_reflexivity read start X)
  exact (((readMotive read start chosen meaning X).value.natural line (reverseLineSub d)).symm.trans
    (congrArg (fun value => chosen.data.family.family.total.restrict value (reverseLineSub d))
      (selected_whole read start chosen meaning motion X laws atRefl))).trans
        (congrArg (fun value => chosen.data.family.family.total.restrict
          (chosen.data.decoded.motive.filler value) (reverseLineSub d)) chartRefl)

end
end NatCubical.Glue.Sections.SignatureNativePrefixResolvedMemberJ
