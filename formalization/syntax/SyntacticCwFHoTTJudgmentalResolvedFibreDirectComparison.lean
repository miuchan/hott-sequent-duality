import CubicalSignatureSimplicialFibreComparisonCone
import CubicalSignatureSimplicialNerveHomotopyWhiskering
import SyntacticCwFHoTTJudgmentalResolvedHammockFibre

namespace SyntacticCwF.HoTTComprehension.Judgmental.Identities

open NatCubical.Glue.Sections
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.OperationalHypercovers (Cocycle)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse Functor Transformation)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialDependentSections (left)
open SignatureSimplicialFibreFromBaseVertex (strictFibre strictToHomotopy)
open SignatureSimplicialFibreComparisonCone (coneMotion comparison)
open SignatureSimplicialNamedHomotopyFibre (fibre enterFibre)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureMarkedRoofTargetChange (post)
open SyntacticCwF.Hammock.RoofEndpointComma (sectionsToComma sectionsForget sectionsToBoundary)
open FibrantSlice.RoofEndpointTransport (toQuillenFibre)
open FibrantSlice.FunctionalReplacement (includeAcyclic acyclicToHammock_include)
open HammockRoofWords (sliceWeakToHammock)

noncomputable section

variable {Γ : TelescopeContext} (A : Family Γ) (a b : Member A)

private abbrev base := FibrantSlice.terminal Γ
private abbrev weak {X Y : FibrantSlice.Object Γ} (f : FibrantSlice.Arrow X Y) := FibrantSlice.Weak f
private abbrev type := familyRepresentative A
private abbrev original := Simplicial.nerve (HammockRoofWords.sliceAcyclicRoofs base (fixedEndpointObject A a b))
private abbrev resolution := endpointPostFunctor (type A)
private abbrev projection := QuillenB.baseNerve (resolution A)
private abbrev graph := Simplicial.vertex (D := FibrantSlice.weakRoofs base (endpointObject (type A))) (resolvedBoundary A a b)

private theorem terminalUnique {R : FibrantSlice.Object Γ} (first next : FibrantSlice.Arrow R base) : first = next :=
  (FibrantSlice.toTerminal_unique first).trans (FibrantSlice.toTerminal_unique next).symm

private def comma :=
  sectionsToComma (C := FibrantSlice.category Γ) weak base (writtenBoundary A a b)
    (FibrantSlice.marked_identity base).2 (writtenEndpointPullback A a b) terminalUnique

private abbrev readAcyclic := includeAcyclic base (fixedEndpointObject A a b)

private abbrev roofRoute :=
  ((readAcyclic A a b).comp (comma A a b)).comp
    ((toQuillenFibre (writtenEnds (type A)) (resolvedBoundary A a b)).comp
      (QuillenB.atVertex (resolution A) (Nerve.identity _) (resolvedBoundary A a b)))

/-- The original identity roof is a simplex in the exact strict
    named fibre of the global weak-roof comma resolution. -/
def identityResolvedCone : Simplicial.Map (original A a b) (strictFibre (projection A) (graph A a b)) :=
  ((Simplicial.nerveMap (readAcyclic A a b)).thenMap (Simplicial.nerveMap (comma A a b))).thenMap
    ((Simplicial.nerveMap (toQuillenFibre (writtenEnds (type A)) (resolvedBoundary A a b))).thenMap
      (QuillenB.strictVertexChart (resolution A) (resolvedBoundary A a b)))

theorem identityResolvedCone_enters :
    (identityResolvedCone A a b).thenMap (strictToHomotopy (projection A) (graph A a b)) =
      identityToResolvedFibre A a b := rfl

private abbrev transportedWhole :=
  ((identityResolvedCone A a b).thenMap (left (projection A) (graph A a b))).thenMap (resolvedSource (type A))

private theorem wholeCompose_reads :
    ((comma A a b).comp (toQuillenFibre (writtenEnds (type A)) (resolvedBoundary A a b))).comp
      ((QuillenB.atVertex (resolution A) (Nerve.identity _) (resolvedBoundary A a b)).comp
        (QuillenB.source (resolution A) (Nerve.identity _))) =
    post (C := FibrantSlice.category Γ) weak base (writtenEndpointPullback A a b).right :=
  sectionsForget (C := FibrantSlice.category Γ) weak base (writtenEnds (type A))
    (writtenBoundary A a b) (FibrantSlice.marked_identity base).2 (writtenEndpointPullback A a b) terminalUnique

/-- The source of the resolved comma motion has exactly the original
    whole-path roof and original hammock readback in every degree. -/
theorem identityResolvedCone_whole : transportedWhole A a b = wholeHammock A a b := by
  let first := readAcyclic A a b
  let oldPost := post (C := FibrantSlice.category Γ) FibrantSlice.Marked base (writtenEndpointPullback A a b).right
  let weakPost := post (C := FibrantSlice.category Γ) weak base (writtenEndpointPullback A a b).right
  let asWeak := includeAcyclic base (wholePathObject (type A))
  let entrance := sliceWeakToHammock base (wholePathObject (type A))
  let joint := ((comma A a b).comp (toQuillenFibre (writtenEnds (type A)) (resolvedBoundary A a b))).comp
    ((QuillenB.atVertex (resolution A) (Nerve.identity _) (resolvedBoundary A a b)).comp
      (QuillenB.source (resolution A) (Nerve.identity _)))
  change ((Simplicial.nerveMap first).thenMap ((Simplicial.nerveMap joint).thenMap entrance)) = _
  have firstRead :=
    congrArg (fun select => (Simplicial.nerveMap first).thenMap ((Simplicial.nerveMap select).thenMap entrance))
      (wholeCompose_reads A a b)
  have interchange : first.comp weakPost = oldPost.comp asWeak := rfl
  have secondRead := congrArg (fun select => (Simplicial.nerveMap select).thenMap entrance) interchange
  exact firstRead.trans (secondRead.trans
    (congrArg (Simplicial.nerveMap oldPost).thenMap (acyclicToHammock_include base (wholePathObject (type A)))))

private def toOriginalPoint {S X Y : Simplicial} {f : Simplicial.Map X Y}
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q)
    (read : Simplicial.Map S (fibre f p)) : Simplicial.Map S (fibre f q) :=
  same ▸ read

private def homToOriginalPoint {S X Y : Simplicial} {f : Simplicial.Map X Y}
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q)
    {first next : Simplicial.Map S (fibre f p)} (move : Simplicial.Homotopy first next) :
    Simplicial.Homotopy (toOriginalPoint same first) (toOriginalPoint same next) := by
  cases same
  exact move

private theorem toOriginalPoint_precompose {D S X Y : Simplicial} {f : Simplicial.Map X Y}
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q)
    (before : Simplicial.Map D S) (read : Simplicial.Map S (fibre f p)) :
    toOriginalPoint same (before.thenMap read) = before.thenMap (toOriginalPoint same read) := by
  cases same
  rfl

private abbrev motion := coneMotion (projection A) (endpointHammock (type A)) (resolvedSource (type A))
  (resolvedTarget (type A)) (resolvedMotion (type A)) (graph A a b) (identityResolvedCone A a b)

/-- Take one direct lift of the actual weak-roof comma route into the
    target Kan endpoint fibre. This lift uses the original written
    section roof before any global horn factorization of the source. -/
def identityDirectResolvedHammockFibre : Simplicial.Map (original A a b) (EndpointFibre A a b) :=
  toOriginalPoint (resolvedGraphReads A a b)
    (enterFibre (endpointHammock (type A)) ((graph A a b).thenMap (resolvedTarget (type A)))
      (transportedWhole A a b) (motion A a b))

/-- The actual global resolved map agrees with that one direct lift
    up to an actual homotopy in the same named endpoint fibre. -/
def identityResolvedHammockFibre_direct :
    Simplicial.Homotopy (identityResolvedHammockFibre A a b) (identityDirectResolvedHammockFibre A a b) := by
  let selected := SignatureSimplicialFibreComparison.map (projection A) (endpointHammock (type A))
    (resolvedSource (type A)) (resolvedTarget (type A)) (resolvedMotion (type A)) (graph A a b)
  let same := resolvedGraphReads A a b
  let moved := homToOriginalPoint same
    (comparison (projection A) (endpointHammock (type A)) (resolvedSource (type A)) (resolvedTarget (type A))
      (resolvedMotion (type A)) (graph A a b) (identityResolvedCone A a b))
  have transport : toOriginalPoint same (((identityResolvedCone A a b).thenMap
      (strictToHomotopy (projection A) (graph A a b))).thenMap selected) = identityResolvedHammockFibre A a b := by
    exact (toOriginalPoint_precompose same _ selected).trans
      (congrArg (fun begin => begin.thenMap (toOriginalPoint same selected)) (identityResolvedCone_enters A a b))
  exact transport ▸ moved

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.GuardedCarrierReflection.LocalizedEquivalence
  (precomp postcomp)
open SignatureSimplicialNerveHomotopyWhiskering (pre_value post_value congr_value)

private abbrev acyclicMotion :=
  sectionsToBoundary (C := FibrantSlice.category Γ) FibrantSlice.Marked base (writtenEnds (type A))
    (writtenBoundary A a b) (FibrantSlice.marked_identity base) (writtenEndpointPullback A a b) terminalUnique

private abbrev targetInclusion := includeAcyclic base (endpointObject (type A))
private abbrev weakMotion := QuillenB.route (resolution A) (Nerve.identity _)

private abbrev acyclicLower :=
  (post (C := FibrantSlice.category Γ) FibrantSlice.Marked base (writtenEndpointPullback A a b).right).comp
    (post (C := FibrantSlice.category Γ) FibrantSlice.Marked base (writtenEnds (type A)))

private theorem lowerRoute_reads :
    (roofRoute A a b).comp ((QuillenB.source (resolution A) (Nerve.identity _)).comp (resolution A)) =
      (acyclicLower A a b).comp (targetInclusion A) := by
  let first := readAcyclic A a b
  let left := post (C := FibrantSlice.category Γ) FibrantSlice.Marked base (writtenEndpointPullback A a b).right
  let mid := post (C := FibrantSlice.category Γ) weak base (writtenEndpointPullback A a b).right
  let right := post (C := FibrantSlice.category Γ) FibrantSlice.Marked base (writtenEnds (type A))
  let weakRight := resolution A
  let asWeak := includeAcyclic base (wholePathObject (type A))
  let source := (comma A a b).comp (((toQuillenFibre (writtenEnds (type A)) (resolvedBoundary A a b)).comp
      (QuillenB.atVertex (resolution A) (Nerve.identity _) (resolvedBoundary A a b))).comp
    (QuillenB.source (resolution A) (Nerve.identity _)))
  change (first.comp (source.comp weakRight)) = (left.comp right).comp (targetInclusion A)
  have begins : first.comp mid = left.comp asWeak := rfl
  have ends : asWeak.comp weakRight = right.comp (targetInclusion A) := rfl
  exact (congrArg (fun f => (first.comp f).comp weakRight) (wholeCompose_reads A a b)).trans
    ((congrArg (fun f => f.comp weakRight) begins).trans (congrArg left.comp ends))

private theorem refinementHEq {B : TelescopeContext} {X Y : FibrantSlice.Object B}
    {a b a' b' : FibrantSlice.WeakRoof X Y}
    {f : (FibrantSlice.weakRoofs X Y).Hom a b} {g : (FibrantSlice.weakRoofs X Y).Hom a' b'}
    (source : a = a') (target : b = b') (values : HEq f.value g.value) : HEq f g := by
  cases source
  cases target
  exact heq_of_eq (Cocycle.Refinement.ext (D := FibrantSlice.category B) FibrantSlice.Weak (eq_of_heq values))

private theorem componentValue_retag {B : TelescopeContext} {X Y : FibrantSlice.Object B}
    {C : PrincipalMatching.SortCategory} {F F' G : Functor C (HammockRoofWords.sliceAcyclicRoofs X Y)}
    (source : F = F') (same : Transformation F' G = Transformation F G)
    (move : Transformation F' G) (x : C.Obj) :
    HEq ((same.mp move).component x).value (move.component x).value := by
  cases source
  rfl

private theorem routes_value (r : (HammockRoofWords.sliceAcyclicRoofs base (fixedEndpointObject A a b)).Obj) :
    HEq ((precomp (roofRoute A a b) (weakMotion A)).component r)
      ((postcomp (acyclicMotion A a b) (targetInclusion A)).component r) := by
  apply refinementHEq
  · exact congrArg (fun f => f.obj r) (lowerRoute_reads A a b)
  · rfl
  · let marked := @FibrantSlice.Marked Γ
    let graph := writtenBoundary A a b
    let pipe := writtenEndpointPullback A a b
    let check := FibrantSlice.marked_identity (base (Γ := Γ))
    let d := writtenEnds (type A)
    let chosen := sectionsToComma (C := FibrantSlice.category Γ) marked base graph check pipe terminalUnique
    let boundary := SyntacticCwF.Hammock.RoofEndpointComma.graph (C := FibrantSlice.category Γ) marked base graph check
    let commute := SyntacticCwF.Hammock.RoofEndpointComma.toBoundary (C := FibrantSlice.category Γ) marked d boundary
    let plain := precomp chosen commute
    have reads : (acyclicLower A a b) = chosen.comp
        ((SyntacticCwF.Hammock.RoofEndpointComma.forget (C := FibrantSlice.category Γ) marked d boundary).comp
          (post (C := FibrantSlice.category Γ) marked base d)) :=
      (congrArg (fun value => value.comp (post (C := FibrantSlice.category Γ) marked base d))
        (sectionsForget (C := FibrantSlice.category Γ) marked base d graph check pipe terminalUnique)).symm
    have located : HEq ((acyclicMotion A a b).component r).value (plain.component r).value :=
      componentValue_retag reads _ plain r
    exact located.symm

private theorem routes_whole {n : Nat} (r : (original A a b).grade n) (clock : Nerve.OrdinalMap n 1) :
    (Nerve.transformationHomotopy (weakMotion A)).value ((Simplicial.nerveMap (roofRoute A a b)).apply r) clock =
      Nerve.map (targetInclusion A) ((Nerve.transformationHomotopy (acyclicMotion A a b)).value r clock) := by
  exact (pre_value (weakMotion A) (roofRoute A a b) r clock).symm.trans
    ((congr_value _ _ (lowerRoute_reads A a b) rfl (routes_value A a b) r clock).trans
      (post_value (acyclicMotion A a b) (targetInclusion A) r clock))

private theorem value_retag {X Y : Simplicial} {f g f' g' : Simplicial.Map X Y}
    (source : f = f') (target : g = g') (move : Simplicial.Homotopy f g) {n : Nat}
    (x : X.grade n) (time : Nerve.OrdinalMap n 1) :
    (show Simplicial.Homotopy f' g' from source ▸ target ▸ move).value x time = move.value x time := by
  cases source
  cases target
  rfl

private theorem resolved_value {n : Nat} (r : (original A a b).grade n) (clock : Nerve.OrdinalMap n 1) :
    (motion A a b).value r clock =
      (resolvedTarget (type A)).apply
        ((Nerve.transformationHomotopy (weakMotion A)).value ((Simplicial.nerveMap (roofRoute A a b)).apply r) clock) := by
  change (resolvedMotion (type A)).value ((Simplicial.nerveMap (roofRoute A a b)).apply r) clock = _
  unfold resolvedMotion
  exact value_retag _ rfl _ _ _

private theorem direct_value {n : Nat} (r : (original A a b).grade n) (clock : Nerve.OrdinalMap n 1) :
    (endpointHammockHomotopy A a b).value r clock =
      (HammockRoofWords.sectionToHammock (endpointObject (type A))).apply
        ((Nerve.transformationHomotopy (acyclicMotion A a b)).value r clock) := by
  unfold endpointHammockHomotopy
  exact value_retag _ _ _ r clock

/-- The global weak-roof motion and the original acyclic-roof cone
    traverse the exact same whole endpoint hammock in every degree. -/
theorem resolvedMotion_reads_direct {n : Nat} (r : (original A a b).grade n) (clock : Nerve.OrdinalMap n 1) :
    (motion A a b).value r clock = (endpointHammockHomotopy A a b).value r clock := by
  let ladder := (Nerve.transformationHomotopy (acyclicMotion A a b)).value r clock
  have read := congrArg (fun map => map.apply ladder) (acyclicToHammock_include base (endpointObject (type A)))
  exact (resolved_value A a b r clock).trans
    ((congrArg (resolvedTarget (type A)).apply (routes_whole A a b r clock)).trans
      (read.trans (direct_value A a b r clock).symm))

private theorem enter_relabel {D X Y : Simplicial} (f : Simplicial.Map X Y)
    {p q : Simplicial.Map Simplicial.Point Y} (same : p = q)
    {first next : Simplicial.Map D X} (enters : first = next)
    (h : Simplicial.Homotopy (first.thenMap f) ((Simplicial.point D).thenMap p))
    (k : Simplicial.Homotopy (next.thenMap f) ((Simplicial.point D).thenMap q))
    (agrees : ∀ {n : Nat} (x : D.grade n) (clock : Nerve.OrdinalMap n 1), h.value x clock = k.value x clock) :
    toOriginalPoint same (enterFibre f p first h) = enterFibre f q next k := by
  cases same
  cases enters
  have read : h = k := by
    cases h
    cases k
    congr
    funext n x time
    exact agrees x time
  cases read
  rfl

/-- The one direct lift from the global comma route is precisely the
    earlier one direct lift from the acyclic section roofs. -/
theorem identityDirectResolvedHammockFibre_exact :
    identityDirectResolvedHammockFibre A a b = identityHammockFibre A a b :=
  enter_relabel (endpointHammock (type A)) (resolvedGraphReads A a b) (identityResolvedCone_whole A a b)
    (motion A a b) (endpointHammockHomotopy A a b) (resolvedMotion_reads_direct A a b)

/-- Compare the existing global Quillen-B map and the earlier direct
    acyclic-roof lift in their actual named Kan endpoint fibre. -/
def identityResolvedHammockFibre_original :
    Simplicial.Homotopy (identityResolvedHammockFibre A a b) (identityHammockFibre A a b) :=
  (identityDirectResolvedHammockFibre_exact A a b) ▸ identityResolvedHammockFibre_direct A a b

/-- The original direct lift itself presents the actual named hammock
    fibre, by the verified comparison with the global resolution. -/
def realizedIdentityHammockFibre :
    Inverse (nativeRealization.functor.map (identityHammockFibre A a b)) :=
  (nativeRealization.homotopy (identityResolvedHammockFibre_original A a b)) ▸
    realizedIdentityResolvedHammockFibre A a b

end
end SyntacticCwF.HoTTComprehension.Judgmental.Identities
