import CubicalSignatureNativeStructuralEndpointPullbacks
import CubicalSignatureNativeCheckedEndpointMatchingUniform
import CubicalSignatureNativePrefixExternalPiTerminal
import CubicalSignatureGraphRoofPostcomparison

namespace NatCubical.Glue.Sections.SignatureNativeVaryingEndpointSemantics

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape)
open SignatureNativePrefixCodeLineModels (Endpoint)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativePrefixShapePullbacks (AtPullback)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativeCheckedEndpointMatchingUniform (Preserves)
open SignatureNativePrefixMemberIdentityTerminal (SingletonAlong)
open SignatureNativeStructuralEndpointPullbacks (Structural)
open SignatureNativePrefixCodeDerivation (CodeDerivation)
open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (product)
open SignatureNativePrefixCodeMeaningSubstitution
  (freshUniverse_endpoint retainUniverse retainUniverse_endpoint shiftVariable_endpoint along_endpoint)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback Cocycle)
open GuardedCarrierReflection.Localization (includeMaps inverts descend)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {S : Shape P.paths}

/-- A concrete endpoint interpreted on a varying old prefix, with the two
    presheaf pullback comparisons and the original relative mark test. -/
structure DiagramData (entry : Endpoint S) where
  arity : P.Supported S
  totals : EndpointSupport P entry
  marked : Preserves (P := P) entry
  terminal : SingletonAlong (entry.family P.terminal.obj).family.projection (Map.identityMap (S.space P.terminal.obj))

section ExactEndpoint

variable (entry : Endpoint S)

/-- The endpoint diagram selects the actual universe at every old model. -/
abbrev sectionFunctor : Functor P.models (P.adjoinUniverse S).models := entry.asFunctor

abbrev forget : Functor (P.adjoinUniverse S).models P.models := SignatureNativePrefixUniverseModels.forget S

theorem section_forget : (sectionFunctor entry).comp (forget (P := P) (S := S)) = RoofNerves.Nerve.identity P.models := rfl

variable {entry} (data : DiagramData (P := P) entry)

include data in
theorem section_marked {X Y : P.models.Obj} (f : P.models.Hom X Y) (mark : P.Marked f) :
    (P.adjoinUniverse S).Marked ((sectionFunctor entry).map f) := ⟨mark, data.marked f mark⟩

/-- The endpoint sends the actual old terminal object to a terminal
    extension. A thin single fibre suffices; no equality of Kan choices is used. -/
def terminalArrow (source : Model S) : Arrow source (entry.asModel P.terminal.obj) where
  old := P.terminal.arrow source.old
  value := ⟨(source.projection.thenMap (S.change (P.terminal.arrow source.old))).thenMap data.terminal.sectionMap,
    fun _ => (data.terminal.chosen _).property⟩

include data in
theorem terminalArrow_unique (source : Model S) (other : Arrow source (entry.asModel P.terminal.obj)) :
    other = terminalArrow data source := by
  have same := P.terminal.unique other.old
  refine Arrow.ext same (Map.equal_of_apply_eq fun point => ?_)
  exact data.terminal.thin _
    ((other.value.over point).trans (congrArg (fun f => (S.change f).apply (source.projection.apply point)) same))
    ((terminalArrow data source).value.over point)

section Pullback

variable (entry) {X Y Z : P.models.Obj} {a : P.models.Hom X Z} {b : P.models.Hom Y Z} (old : Pullback a b)
  (arity : AtPullback S old)
  (totals : TotalPullback (entry.change a).value (entry.change b).value
    (entry.change old.left).value (entry.change old.right).value)

private theorem renderSquare :
    (SignatureNativePrefixUniverseModels.category S).thenDo ((sectionFunctor entry).map old.left) ((sectionFunctor entry).map a) =
      (SignatureNativePrefixUniverseModels.category S).thenDo ((sectionFunctor entry).map old.right) ((sectionFunctor entry).map b) :=
  ((sectionFunctor entry).map_comp old.left a).symm.trans
    ((congrArg (sectionFunctor entry).map old.square).trans ((sectionFunctor entry).map_comp old.right b))

variable {U : Model S} (left : Arrow U (entry.asModel X)) (right : Arrow U (entry.asModel Y))
  (same : left.thenMap ((sectionFunctor entry).map a) = right.thenMap ((sectionFunctor entry).map b))

private abbrev liftBase := old.lift left.old right.old (congrArg Arrow.old same)
private abbrev liftTotal := totals.lift left.value.value right.value.value (congrArg (fun f => f.value.value) same)

include arity in
private def lift : Arrow U (entry.asModel old.apex) where
  old := liftBase entry old left right same
  value := ⟨liftTotal entry old totals left right same, fun point => by
    let value := (liftTotal entry old totals left right same).apply point
    let core := liftBase entry old left right same
    let source := U.projection.apply point
    apply arity.ext_at
    · exact ((entry.change old.left).over value).symm.trans
        ((congrArg (entry.family X).family.projection.apply
          (congrArg (fun map : Map U.total (entry.family X).family.total => map.apply point) (totals.lift_left left.value.value right.value.value (congrArg (fun f => f.value.value) same)))).trans
          ((left.value.over point).trans
            ((congrArg (fun move => (S.change move).apply source) (old.lift_left left.old right.old (congrArg Arrow.old same))).symm.trans
              (congrArg (fun map => map.apply source) (S.change_comp core old.left)))))
    · exact ((entry.change old.right).over value).symm.trans
        ((congrArg (entry.family Y).family.projection.apply
          (congrArg (fun map : Map U.total (entry.family Y).family.total => map.apply point) (totals.lift_right left.value.value right.value.value (congrArg (fun f => f.value.value) same)))).trans
          ((right.value.over point).trans
            ((congrArg (fun move => (S.change move).apply source) (old.lift_right left.old right.old (congrArg Arrow.old same))).symm.trans
              (congrArg (fun map => map.apply source) (S.change_comp core old.right)))))⟩

/-- The selected old cone remains a categorical pullback in the actual
    enlarged universe. The old lift and paired total map are the two
    components of the unique lifted arrow. -/
def sectionPullback : Pullback ((sectionFunctor entry).map a) ((sectionFunctor entry).map b) where
  apex := entry.asModel old.apex
  left := (sectionFunctor entry).map old.left
  right := (sectionFunctor entry).map old.right
  square := renderSquare entry old
  lift := lift entry old arity totals
  lift_left left right same := Arrow.ext (old.lift_left _ _ _)
    (totals.lift_left left.value.value right.value.value (congrArg (fun f => f.value.value) same))
  lift_right left right same := Arrow.ext (old.lift_right _ _ _)
    (totals.lift_right left.value.value right.value.value (congrArg (fun f => f.value.value) same))
  unique left right same candidate readLeft readRight := Arrow.ext
    (old.unique left.old right.old (congrArg Arrow.old same) candidate.old
      (congrArg Arrow.old readLeft) (congrArg Arrow.old readRight))
    (totals.lift_unique left.value.value right.value.value (congrArg (fun f => f.value.value) same)
      candidate.value.value (congrArg (fun f => f.value.value) readLeft) (congrArg (fun f => f.value.value) readRight))

end Pullback

/-- In particular the regular chosen cone is preserved by the section. -/
def regularPullback {X Y Z : P.models.Obj} (a : P.models.Hom X Z) (b : P.models.Hom Y Z) (fib : P.Fibration b) :
    Pullback ((sectionFunctor entry).map a) ((sectionFunctor entry).map b) :=
  sectionPullback entry (P.pullback a b fib).1.cone (data.arity a b fib) (data.totals a b fib)

/-- The same is true for the actual separately selected marked cone. -/
def markedPullback {X Y Z : P.models.Obj} (a : P.models.Hom X Z) (b : P.models.Hom Y Z) (mark : P.Marked b) :
    Pullback ((sectionFunctor entry).map a) ((sectionFunctor entry).map b) :=
  sectionPullback entry (P.markedPullback a b mark).val.cone
    (SignatureNativePrefixCodeLinePairMarkedPullback.markedSupport P S data.arity a b mark)
    (EndpointSupport.marked P data.totals a b mark)

include data in
theorem markedPullback_left {X Y Z : P.models.Obj} (a : P.models.Hom X Z) (b : P.models.Hom Y Z) (mark : P.Marked b) :
    (P.adjoinUniverse S).Marked (markedPullback data a b mark).left :=
  section_marked data _ (P.markedPullback a b mark).property

/-- The native endpoint gives an actual functor on roof diagrams and their
    original refinements. These are the marked roofs of the two prefixes. -/
def roofFunctor (X Y : P.models.Obj) :
    Functor (Cocycle.category P.Marked X Y)
      (Cocycle.category (P.adjoinUniverse S).Marked (entry.asModel X) (entry.asModel Y)) :=
  SignatureGraphRoofPostcomparison.render (sectionFunctor entry) P.Marked (P.adjoinUniverse S).Marked
    (section_marked data) X Y

/-- The literal relative functor also descends to the ordinary marked localization. -/
def localized : Functor (GuardedCarrierReflection.Localization.category P.Marked)
    (GuardedCarrierReflection.Localization.category (P.adjoinUniverse S).Marked) :=
  descend P.Marked ((sectionFunctor entry).comp (includeMaps (P.adjoinUniverse S).Marked))
    (fun f mark => inverts (P.adjoinUniverse S).Marked ((sectionFunctor entry).map f) (section_marked data f mark))

end ExactEndpoint

section Structural

variable {host : Host.{u}} {scope : Scope.{u}} {site : Site P.paths scope} {written : RawTerm}

/-- Nonopaque structural codes need no extra premise for the native relative mark. -/
theorem structuralCertificate (tree : CodeDerivation host site written) :
    Structural tree → SignatureNativeCheckedEndpointMatchingUniform.Certificate tree := by
  induction tree with
  | known _ => exact False.elim
  | fresh _ => exact id
  | retainUniverse _ prior => exact prior
  | shift _ _ _ _ prior => exact prior
  | positive _ _ prior => exact prior
  | decodedPositive _ _ prior => exact prior
  | externalProduct _ _ prior => exact prior

private abbrev AtTerminal (entry : Endpoint S) :=
  SingletonAlong (entry.family P.terminal.obj).family.projection (Map.identityMap (S.space P.terminal.obj))

private def terminalReindex {D A : Shape P.paths} (entry : Endpoint D)
    (site : SignatureNativePrefixExpressions.Morphism A D) (original : AtTerminal (P := P) entry) :
    AtTerminal (P := P) (SignatureNativePrefixCodeLineEndpointSubstitution.reindex entry site) :=
  SignatureNativePrefixExternalPiTerminal.reindex _ original (site.map P.terminal.obj)

/-- At the actual terminal prefix the selected family has a unique member
    at every probe. This survives the actual substitutions and compact Π. -/
def structuralTerminal (tree : CodeDerivation host site written) (structural : Structural tree) :
    AtTerminal (P := P) (S := site.input) tree.evaluate.endpoint := by
  clear S
  induction tree with
  | known _ => exact structural.elim
  | @fresh old scope origin =>
    exact (freshUniverse_endpoint host origin).symm ▸ SignatureNativePrefixExternalPiTerminal.unit _ rfl
  | @retainUniverse old _ origin _ body recurse =>
    change AtTerminal (P := old.adjoinUniverse origin.input) (S := (SignatureNativePrefixCodeMeaningSubstitution.freshSite origin).input)
      (retainUniverse body.evaluate).endpoint
    rw [retainUniverse_endpoint]
    exact recurse structural
  | shift sub weakening names body recurse =>
    exact (shiftVariable_endpoint sub _ body.evaluate weakening names).symm ▸
      terminalReindex body.evaluate.endpoint sub.arity (recurse structural)
  | positive step body recurse =>
    exact ((step.body body.evaluate).apply_endpoint step.operand step.picked step.index).symm ▸
      terminalReindex body.evaluate.endpoint step.substitution.arity (recurse structural)
  | decodedPositive step body recurse =>
    exact (along_endpoint body.evaluate step.substitution (step.interpret body.evaluate).checked (step.name body.evaluate)).symm ▸
      terminalReindex body.evaluate.endpoint step.substitution.arity (recurse structural)
  | externalProduct selected body recurse =>
    exact SignatureNativePrefixExternalPiTerminal.productSingleton selected body.evaluate _ (recurse structural)

/-- The actual interpreted code endpoint carries terminality and preservation
    of chosen regular and marked cones, and descends with its original marking. -/
def structuralDiagram (tree : CodeDerivation host site written) (structural : Structural tree) :
    DiagramData (P := P) tree.evaluate.endpoint where
  arity := P.generated_supported site.generated
  totals := SignatureNativeStructuralEndpointPullbacks.support tree structural
  marked := SignatureNativeCheckedEndpointMatchingUniform.preserves tree (structuralCertificate tree structural)
  terminal := structuralTerminal tree structural

end Structural
end
end NatCubical.Glue.Sections.SignatureNativeVaryingEndpointSemantics
