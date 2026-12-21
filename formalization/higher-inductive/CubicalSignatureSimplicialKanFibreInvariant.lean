import CubicalSignatureSimplicialFibrationRecognition
import CubicalSignatureSimplicialTrivialInversion
import CubicalSignatureSimplicialFibreFromBaseVertex

namespace NatCubical.Glue.Sections.SignatureSimplicialKanFibreInvariant

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialDependentSections (pullback left right baseChangeKan)
open SignatureSimplicialTrivialExtension (Trivial pullbackTrivial)
open SignatureSimplicialTrivialInversion (inverseInRealization)
open SignatureSimplicialFibrationRecognition (trivialOfInverted)
open SignatureSimplicialFibrantTests (composeKan)
local notation "IsKan" => SignatureSimplicialHorn.Kan
open SignatureSimplicialHornCompletion (replaced left_lifts right_kan factorizes)
open SignatureSimplicialFiltrationLifting (Square)
open SignatureSimplicialHornGridAttachment (basicProducts)

universe u
noncomputable section

variable {X Y K V : Simplicial.{u}} {p : Simplicial.Map X K} {q : Simplicial.Map Y K}

/-- The actual map of strict pullbacks of a map over the same base.
    The coordinate in the incoming simplicial set is unchanged. -/
def mapFibre (point : Simplicial.Map V K) (f : Simplicial.Map X Y)
    (over : f.thenMap q = p) : Simplicial.Map (pullback p point) (pullback q point) where
  apply x := ⟨(f.apply x.val.1, x.val.2),
    (congrArg (fun map => map.apply x.val.1) over).trans x.property⟩
  natural a x := Subtype.ext (Prod.ext (f.natural a x.val.1) rfl)

section TrivialFibre

variable (point : Simplicial.Map V K) (f : Simplicial.Map X Y) (over : f.thenMap q = p)

private def chart : Simplicial.Map (pullback p point) (pullback f (left q point)) where
  apply x := ⟨(x.val.1, (mapFibre point f over).apply x), rfl⟩
  natural shape x := Subtype.ext (Prod.ext rfl ((mapFibre point f over).natural shape x))

private def chartBack : Simplicial.Map (pullback f (left q point)) (pullback p point) where
  apply x := ⟨(x.val.1, x.val.2.val.2),
    (congrArg (fun map => map.apply x.val.1) over).symm.trans
      ((congrArg q.apply x.property).trans x.val.2.property)⟩
  natural _ _ := rfl

private def chartInverse : Inverse (E := Simplicial.category) (chart point f over) :=
  ⟨chartBack point f over, rfl, Simplicial.Map.ext fun x =>
    Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext x.property rfl)))⟩

set_option maxHeartbeats 1800000 in
/-- A trivial fibration over the base gives an inverted map on the
    actual named strict fibres. -/
def realizedTrivialFibre (trivial : Trivial f) :
    Inverse (nativeRealization.functor.map (mapFibre point f over)) := by
  let exactChart := chartInverse point f over
  have first := nativeRealization.strictInverse (chart point f over) exactChart.inv
    exactChart.forward_inv exactChart.inv_forward
  have next := inverseInRealization (right f (left q point)) nativeRealization (pullbackTrivial f (left q point) trivial)
  exact nativeRealization.composed first next

end TrivialFibre

private def removeFirst {T : NatCubical.Glue.Sections.PrincipalMatching.SortCategory} {A B C : T.Obj}
    {a : T.Hom A B} {b : T.Hom B C} (first : Inverse a) (whole : Inverse (T.thenDo a b)) : Inverse b := by
  have reads : T.thenDo first.inv (T.thenDo a b) = b :=
    (T.assoc _ _ _).symm.trans ((congrArg (fun map => T.thenDo map b) first.inv_forward).trans (T.id_then _))
  exact reads ▸ composeInverse ⟨a, first.inv_forward, first.forward_inv⟩ whole

private def removeLast {T : NatCubical.Glue.Sections.PrincipalMatching.SortCategory} {A B C : T.Obj}
    {a : T.Hom A B} {b : T.Hom B C} (last : Inverse b) (whole : Inverse (T.thenDo a b)) : Inverse a := by
  have reads : T.thenDo (T.thenDo a b) last.inv = a :=
    (T.assoc _ _ _).trans ((congrArg (T.thenDo a) last.forward_inv).trans (T.then_id _))
  exact reads ▸ composeInverse whole ⟨b, last.inv_forward, last.forward_inv⟩

private def diagonal (q : Simplicial.Map Y K) : Simplicial.Map Y (pullback q q) :=
  ⟨fun x => ⟨(x, x), rfl⟩, fun _ _ => rfl⟩

private abbrev joint (q : Simplicial.Map Y K) := SignatureSimplicialHornCompletion.right (diagonal q)
private abbrev reflexivity (q : Simplicial.Map Y K) := SignatureSimplicialHornCompletion.left (diagonal q)
private abbrev leftEnd (q : Simplicial.Map Y K) := (joint q).thenMap (left q q)
private abbrev rightEnd (q : Simplicial.Map Y K) := (joint q).thenMap (right q q)

private def pairSwap (q : Simplicial.Map Y K) : Simplicial.Map (pullback q q) (pullback q q) :=
  SignatureSimplicialFibreFromBaseVertex.swap q q

private def kanOfIso {A B : Simplicial.{u}} (a : Simplicial.Map A B) (iso : Inverse (E := Simplicial.category) a) :
    IsKan a := fun horn square => by
  let fill := square.bottom.thenMap iso.inv
  exact ⟨fill, (congrArg (·.thenMap iso.inv) square.commutes).symm.trans (congrArg square.top.thenMap iso.forward_inv),
    congrArg square.bottom.thenMap iso.inv_forward⟩

private def leftEndKan (q : Simplicial.Map Y K) (kan : IsKan q) : IsKan (leftEnd q) := by
  have leftKan : IsKan (left q q) := by
    change IsKan ((pairSwap q).thenMap (right q q))
    exact composeKan _ _ (kanOfIso _ (SignatureSimplicialFibreFromBaseVertex.swapInverse q q)) (baseChangeKan q q kan)
  exact composeKan _ _ (right_kan (diagonal q)) leftKan

private theorem reflexivity_source (q : Simplicial.Map Y K) :
    (reflexivity q).thenMap (leftEnd q) = Simplicial.Map.identity Y :=
  congrArg (·.thenMap (left q q)) (factorizes (diagonal q))

private theorem reflexivity_target (q : Simplicial.Map Y K) :
    (reflexivity q).thenMap (rightEnd q) = Simplicial.Map.identity Y :=
  congrArg (·.thenMap (right q q)) (factorizes (diagonal q))

private theorem ends_over (q : Simplicial.Map Y K) : (leftEnd q).thenMap q = (rightEnd q).thenMap q :=
  Simplicial.Map.ext fun x => ((joint q).apply x).property

set_option maxHeartbeats 1000000 in
private def leftEndTrivial (q : Simplicial.Map Y K) (kan : IsKan q) : Trivial (leftEnd q) := by
  let r := nativeRealization.functor
  let insert := reflexivity q
  let lower := leftEnd q
  have reflexive : Inverse (r.map insert) :=
    SignatureSimplicialCompletionInversion.inverseFromLifts insert basicProducts
      (fun test witness => left_lifts (diagonal q) test (Classical.choice witness))
  have identity : Inverse (nativeRealization.functor.map (Simplicial.Map.identity Y)) :=
    nativeRealization.strictInverse (Simplicial.Map.identity Y) (Simplicial.Map.identity Y) rfl rfl
  have composite : Inverse (r.map (insert.thenMap lower)) :=
    (reflexivity_source q).symm ▸ identity
  have lowerInverse : Inverse (r.map lower) :=
    removeFirst reflexive ((r.map_comp insert lower).symm ▸ composite)
  exact fun {_ _} test mono => trivialOfInverted lower (leftEndKan q kan) lowerInverse test mono

section Factor

variable (f : Simplicial.Map X Y) (over : f.thenMap q = p)

private def pairMap : Simplicial.Map (pullback p q) (pullback q q) where
  apply x := ⟨(f.apply x.val.1, x.val.2),
    (congrArg (fun map => map.apply x.val.1) over).trans x.property⟩
  natural a x := Subtype.ext (Prod.ext (f.natural a x.val.1) rfl)

private abbrev sourcePath := pullback (joint q) (pairMap f over)
private abbrev sourceLeg : Simplicial.Map (sourcePath f over) X := (right (joint q) (pairMap f over)).thenMap (left p q)
private abbrev targetLeg : Simplicial.Map (sourcePath f over) Y := (right (joint q) (pairMap f over)).thenMap (right p q)
private abbrev pathOver := (sourceLeg f over).thenMap p

private theorem targetOver : (targetLeg f over).thenMap q = pathOver f over :=
  Simplicial.Map.ext fun x => x.val.2.property.symm

private def graph : Simplicial.Map X (sourcePath f over) where
  apply x := ⟨((reflexivity q).apply (f.apply x), ⟨(x, f.apply x), (congrArg (fun map => map.apply x) over).symm⟩),
    congrArg (fun map => map.apply (f.apply x)) (factorizes (diagonal q))⟩
  natural a x := Subtype.ext (Prod.ext
    (((congrArg (reflexivity q).apply (f.natural a x)).trans ((reflexivity q).natural a (f.apply x))))
    (Subtype.ext (Prod.ext rfl (f.natural a x))))

private theorem graphTarget : (graph f over).thenMap (targetLeg f over) = f := rfl

private def readSource : Simplicial.Map (sourcePath f over) (pullback (leftEnd q) f) where
  apply x := ⟨(x.val.1, x.val.2.val.1), congrArg (fun point => point.val.1) x.property⟩
  natural _ _ := rfl

private def nameSource : Simplicial.Map (pullback (leftEnd q) f) (sourcePath f over) where
  apply x := ⟨(x.val.1, ⟨(x.val.2, (rightEnd q).apply x.val.1),
    (congrArg (fun map => map.apply x.val.2) over).symm.trans
      ((congrArg q.apply x.property.symm).trans ((joint q).apply x.val.1).property)⟩),
    Subtype.ext (Prod.ext x.property rfl)⟩
  natural a x := Subtype.ext (Prod.ext rfl (Subtype.ext (Prod.ext rfl ((rightEnd q).natural a x.val.1))))

private def readSourceInverse : Inverse (E := Simplicial.category) (readSource f over) :=
  ⟨nameSource f over,
    Simplicial.Map.ext (fun x => Subtype.ext (Prod.ext rfl
      (Subtype.ext (Prod.ext rfl (congrArg (fun point => point.val.2) x.property))))), rfl⟩

private def sourceTrivial (kan : IsKan q) : Trivial (sourceLeg f over) := fun i mono square => by
  let restricted : Trivial (right (leftEnd q) f) := pullbackTrivial (leftEnd q) f (leftEndTrivial q kan)
  let read := (readSourceInverse f over)
  let lift := restricted i mono ⟨square.top.thenMap (readSource f over), square.bottom, square.commutes⟩
  exact ⟨lift.map.thenMap read.inv,
    (congrArg (·.thenMap read.inv) lift.readsTop).trans (congrArg square.top.thenMap read.forward_inv),
    lift.readsBottom⟩

private def targetKan (kan : IsKan p) : IsKan (targetLeg f over) :=
  composeKan _ _ (baseChangeKan (joint q) (pairMap f over) (right_kan (diagonal q))) (baseChangeKan p q kan)

variable (point : Simplicial.Map V K)

/-- An inverted map between Kan fibrations over a common base stays
    inverted after arbitrary strict base change. The proof uses the
    actual diagonal horn factor and the two trivial endpoint projections. -/
def realizedMapFibre (sourceKan : IsKan p) (targetKanProof : IsKan q)
    (inverted : Inverse (nativeRealization.functor.map f)) :
    Inverse (nativeRealization.functor.map (mapFibre point f over)) := by
  let r := nativeRealization.functor
  let src := sourceLeg f over
  let out := targetLeg f over
  let entry := graph f over
  have sourceInv := inverseInRealization src nativeRealization (sourceTrivial f over targetKanProof)
  have entrySrc : entry.thenMap src = Simplicial.Map.identity X := rfl
  have totalSrc : Inverse (r.map (entry.thenMap src)) :=
    entrySrc.symm ▸ nativeRealization.strictInverse
      (Simplicial.Map.identity X) (Simplicial.Map.identity X) rfl rfl
  have entryInv : Inverse (r.map entry) :=
    removeLast sourceInv ((r.map_comp entry src).symm ▸ totalSrc)
  have totalOut : Inverse (r.map (entry.thenMap out)) := (graphTarget f over).symm ▸ inverted
  have outInv : Inverse (r.map out) :=
    removeFirst entryInv ((r.map_comp entry out).symm ▸ totalOut)
  have outTrivial : Trivial out := fun test mono => trivialOfInverted out (targetKan f over sourceKan) outInv test mono
  let srcFibre := mapFibre point src (q := p) (p := pathOver f over) rfl
  let outFibre := mapFibre point out (q := q) (p := pathOver f over) (targetOver f over)
  have srcFibreInv : Inverse (r.map srcFibre) := realizedTrivialFibre point src rfl (sourceTrivial f over targetKanProof)
  have outFibreInv : Inverse (r.map outFibre) := realizedTrivialFibre point out (targetOver f over) outTrivial
  let entryFibre := mapFibre point entry (q := pathOver f over) (p := p) rfl
  have entrySrcFibre : entryFibre.thenMap srcFibre = Simplicial.Map.identity _ := rfl
  have totalFibre : Inverse (r.map (entryFibre.thenMap srcFibre)) :=
    entrySrcFibre.symm ▸ nativeRealization.strictInverse _ (Simplicial.Map.identity _) rfl rfl
  have entryFibreInv : Inverse (r.map entryFibre) :=
    removeLast srcFibreInv ((r.map_comp entryFibre srcFibre).symm ▸ totalFibre)
  have reads : entryFibre.thenMap outFibre = mapFibre point f over := rfl
  exact reads ▸ nativeRealization.composed entryFibreInv outFibreInv

end Factor
end
end NatCubical.Glue.Sections.SignatureSimplicialKanFibreInvariant
