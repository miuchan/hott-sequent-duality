import CubicalSignatureNativeResolvedCodeIdentityAnchoredJ
import CubicalSignatureNativeBasedJAllFillers

namespace NatCubical.Glue.Sections.SignatureNativeAnchoredJAllReturns

open BoundSides (CubeSub)
open BasedIdentity (PointedFamily)
open BasedIdentity
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Binder Context MotiveJudgement)
open SignatureNativeResolvedCodeIdentityAnchoredJ
  (anchored anchoredWhole anchored_lifts endpointKan liftRequest liftRequest_face result targetMap)
open SignatureNativePrefixRelativeMapSpaces (Product)
open SignatureNativeRelativeSectionCubes (join join_end evaluate evaluate_end)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownDenominators (UniformFillers)
open BrownMappingPaths (endpoint paths relativeLower relativeLowerUniform)


universe u

noncomputable section

variable {A G : Context.{u}} {code : Map G russellUniverse.{u}} (old : Map A G)
  (cap : Map A (Binder.codes code).scope) (over : cap.thenMap (Binder.codes code).forget = old)
  (upper : NamedLine A russellUniverse.{u})
  (starts : ∀ {d} (p : A.At d), ((Binder.codes code).endpoint.apply (cap.apply p)).2 = (upper.endpoint false).apply p)

private abbrev requested := liftRequest old cap over upper starts

/-- Retain every complete lift of the same literal proof and pair of endpoint tracks. -/
abbrev Anchors := (relativeLower targetMap.{u}).pullback (requested old cap over upper starts)

def input : Map (Anchors old cap over upper starts) A :=
  (relativeLower targetMap.{u}).pullbackProjection (requested old cap over upper starts)

def whole : Map (Anchors old cap over upper starts) (paths (paths russellUniverse.{u})) :=
  (relativeLower targetMap.{u}).pullbackForget (requested old cap over upper starts)

def anchorUniform : UniformFillers (over := input old cap over upper starts) Cofibrations.original :=
  (relativeLowerUniform targetMap.{u} endpointKan.{u}).pullback (requested old cap over upper starts)

def chosenAnchor : Map A (Anchors old cap over upper starts) where
  apply p := ⟨(p, anchoredWhole old cap over upper starts p), anchored_lifts old cap over upper starts p⟩
  natural p sub := Subtype.ext (Prod.ext rfl (congrArg (fun q => q.path.2) ((anchored old cap over upper starts).natural p sub)))

theorem chosenAnchor_input : (chosenAnchor old cap over upper starts).thenMap (input old cap over upper starts) = Map.identityMap A := rfl

private abbrev lastProof := (whole old cap over upper starts).thenMap (endpoint (paths russellUniverse.{u}) true)

private theorem lastProof_face (side : Bool) {d : Nat} (q : (Anchors old cap over upper starts).At d) :
    russellUniverse.restrict ((lastProof old cap over upper starts).apply q) (CubeSub.close side) =
      if side then (upper.endpoint true).apply q.val.1 else code.apply (old.apply q.val.1) := by
  have face := congrArg (fun request => request.val.2.point side) q.property
  have read := liftRequest_face old cap over upper starts q.val.1 side
  refine (Box.end_restrict (context := russellUniverse.{u}) q.val.2 (CubeSub.close true) side).symm.trans ?_
  change russellUniverse.restrict (russellUniverse.restrict q.val.2 (CubeSub.close side)) (CubeSub.close true) = _
  refine (congrArg (fun cube => russellUniverse.restrict cube (CubeSub.close true)) (face.trans read)).trans ?_
  cases side
  · exact restrict_weaken_close russellUniverse (code.apply (old.apply q.val.1)) true
  · exact upper.end_at q.val.1 true

/-- Read the whole chosen or unchosen proof at the top of the lift, over its original fixed start. -/
def finalProof : Map (Anchors old cap over upper starts) (Binder.codes code).scope where
  apply q := PointedFamily.constantPath code (old.apply q.val.1) ((lastProof old cap over upper starts).apply q)
    (lastProof_face old cap over upper starts false q)
  natural q sub := PointedFamily.Based.equal (old.natural q.val.1 sub)
    (Sigma.ext ((restrict_weaken_lift G (old.apply q.val.1) sub).trans
      (congrArg (fun value => G.restrict value CubeSub.weaken) (old.natural q.val.1 sub)))
      (heq_of_eq ((lastProof old cap over upper starts).natural q sub)))

theorem finalProof_upper {d : Nat} (q : (Anchors old cap over upper starts).At d) :
    ((Binder.codes code).endpoint.apply ((finalProof old cap over upper starts).apply q)).2 = (upper.endpoint true).apply q.val.1 :=
  lastProof_face old cap over upper starts true q

theorem finalProof_chosen : (chosenAnchor old cap over upper starts).thenMap (finalProof old cap over upper starts) =
    ((anchored old cap over upper starts).atEnd true).value := by
  apply Map.equal_of_apply_eq
  intro d p
  let lifted := (anchored old cap over upper starts).line p
  have base : G.restrict lifted.parameter (CubeSub.close true) = old.apply p :=
    restrict_weaken_close G (old.apply p) true
  refine PointedFamily.Based.equal base.symm (Sigma.ext ?_ HEq.rfl)
  change G.restrict (old.apply p) CubeSub.weaken = G.restrict lifted.path.1 (CubeSub.close true).lift
  exact ((restrict_weaken_lift G lifted.parameter (CubeSub.close true)).trans
    (congrArg (fun q => G.restrict q CubeSub.weaken) base)).symm

variable (motive : MotiveJudgement (Binder.codes code))

/-- Every return retains the complete anchor lift and one complete J filler for its final argument. -/
abbrev Returns := (AllMotiveFillers.argument motive.decoded.motive).pullback (finalProof old cap over upper starts)

def returnAnchor : Map (Returns old cap over upper starts motive) (Anchors old cap over upper starts) :=
  (AllMotiveFillers.argument motive.decoded.motive).pullbackProjection (finalProof old cap over upper starts)

def returnInput : Map (Returns old cap over upper starts motive) A :=
  (returnAnchor old cap over upper starts motive).thenMap (input old cap over upper starts)

def returnFiller : Map (Returns old cap over upper starts motive) (AllMotiveFillers.Fillers motive.decoded.motive) :=
  (AllMotiveFillers.argument motive.decoded.motive).pullbackForget (finalProof old cap over upper starts)

def returnValue : Map (Returns old cap over upper starts motive) motive.family.family.total :=
  (returnFiller old cap over upper starts motive).thenMap (AllMotiveFillers.upper motive.decoded.motive)

theorem returnValue_over : (returnValue old cap over upper starts motive).thenMap motive.family.family.projection =
    (returnAnchor old cap over upper starts motive).thenMap (finalProof old cap over upper starts) := by
  refine (congrArg (returnFiller old cap over upper starts motive).thenMap
    (AllMotiveFillers.upper_over motive.decoded.motive)).trans ?_
  exact Map.equal_of_apply_eq fun q => q.property

/-- Both genuine lifting stages are uniform. Their composite retains the entire returned dependent member. -/
def returnUniform : UniformFillers (over := returnInput old cap over upper starts motive) Cofibrations.original :=
  ((AllMotiveFillers.uniform motive.decoded.motive).pullback (finalProof old cap over upper starts)).compose
    (anchorUniform old cap over upper starts)

def resultIndex : Map motive.family.family.total (Product G russellUniverse.{u}) :=
  ⟨fun q => (q.1.parameter, ((Binder.codes code).endpoint.apply q.1).2), fun q sub =>
    Prod.ext rfl (congrArg Sigma.snd ((Binder.codes code).endpoint.natural q.1 sub))⟩

def inputIndex : Map A (Product G russellUniverse.{u}) :=
  ⟨fun p => (old.apply p, (upper.endpoint true).apply p), fun p sub =>
    Prod.ext (old.natural p sub) ((upper.endpoint true).natural p sub)⟩

/-- The result index retains the original context and the actual final upper code for every filler. -/
theorem returnValue_index : (returnValue old cap over upper starts motive).thenMap (resultIndex motive) =
    (returnInput old cap over upper starts motive).thenMap (inputIndex old upper) := by
  apply Map.equal_of_apply_eq
  intro d q
  have base := congrArg (fun map => map.apply q) (returnValue_over old cap over upper starts motive)
  exact Prod.ext (congrArg (fun arg => arg.parameter) base)
    ((congrArg (fun arg => ((Binder.codes code).endpoint.apply arg).2) base).trans
      (finalProof_upper old cap over upper starts q.val.1))

/-- The literal chosen computation is a section of the two-stage projection. -/
def chosenReturn : Map A (Returns old cap over upper starts motive) where
  apply p :=
    let anchor := (chosenAnchor old cap over upper starts).apply p
    ⟨(anchor, (AllMotiveFillers.chosen motive.decoded.motive).apply ((finalProof old cap over upper starts).apply anchor)), rfl⟩
  natural p sub := Subtype.ext (Prod.ext ((chosenAnchor old cap over upper starts).natural p sub)
    (((AllMotiveFillers.chosen motive.decoded.motive).natural _ sub).trans
      (congrArg (AllMotiveFillers.chosen motive.decoded.motive).apply
        (((finalProof old cap over upper starts).natural _ sub).trans
          (congrArg (finalProof old cap over upper starts).apply ((chosenAnchor old cap over upper starts).natural p sub))))))

theorem chosenReturn_input : (chosenReturn old cap over upper starts motive).thenMap (returnInput old cap over upper starts motive) = Map.identityMap A := rfl

theorem chosenReturn_value : (chosenReturn old cap over upper starts motive).thenMap (returnValue old cap over upper starts motive) =
    ((result old cap over upper starts motive).atEnd true).value := by
  have upperRead := AllMotiveFillers.chosen_upper motive.decoded.motive
  have picked := finalProof_chosen old cap over upper starts
  refine (congrArg (fun map => ((chosenAnchor old cap over upper starts).thenMap (finalProof old cap over upper starts)).thenMap map)
    upperRead).trans ((congrArg (fun map => map.thenMap motive.decoded.motive.eliminateMap) picked).trans ?_)
  exact (evaluate_end (overV := motive.family.family.projection.thenMap (Binder.codes code).forget)
    old (anchored old cap over upper starts) motive.decoded.motive.eliminateMap (Map.identityMap G)
    (Map.equal_of_apply_eq fun p => congrArg (Binder.codes code).forget.apply (motive.decoded.motive.eliminate_at p)) true).symm

variable (first last : Map A (Returns old cap over upper starts motive))
  (firstOver : first.thenMap (returnInput old cap over upper starts motive) = Map.identityMap A)
  (lastOver : last.thenMap (returnInput old cap over upper starts motive) = Map.identityMap A)

/-- All choices of both actual fillings compare over the same old arguments and moving endpoint. -/
def compareReturns : RelativeMapHomotopy (inputIndex old upper) (resultIndex motive) :=
  evaluate (Map.identityMap A)
    (join (returnUniform old cap over upper starts motive) (Map.identityMap A) first last firstOver lastOver)
    (returnValue old cap over upper starts motive) (inputIndex old upper) (returnValue_index old cap over upper starts motive)

theorem compareReturns_end (side : Bool) : ((compareReturns old cap over upper starts motive first last firstOver lastOver).atEnd side).value =
    (if side then last else first).thenMap (returnValue old cap over upper starts motive) :=
  (evaluate_end (Map.identityMap A)
    (join (returnUniform old cap over upper starts motive) (Map.identityMap A) first last firstOver lastOver)
    (returnValue old cap over upper starts motive) (inputIndex old upper) (returnValue_index old cap over upper starts motive) side).trans
    (congrArg (fun map => map.thenMap (returnValue old cap over upper starts motive))
      (join_end (returnUniform old cap over upper starts motive) (Map.identityMap A) first last firstOver lastOver side))

end
end NatCubical.Glue.Sections.SignatureNativeAnchoredJAllReturns
