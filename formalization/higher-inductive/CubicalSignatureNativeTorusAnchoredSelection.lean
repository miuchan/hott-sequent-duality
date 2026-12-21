import CubicalSignatureNativeTorusGraphHornComparison
import CubicalSignatureNativeTorusHornRequestTransport

namespace NatCubical.Glue.Sections.SignatureNativeTorusAnchoredSelection

open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeTorusCheckedHornNames (selected wedgeMap)
open SignatureNativeTorusHornReads (ambientBox ambientAllowed ambientRead selected_iff)
open SignatureNativeTorusHornRequestTransport (ambientBox_map reads_of_wedge)
open SignatureNativeTorusHornFillerTrajectories (map_fill)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeTorusHornAttachment (FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRelativeKanSmallness (Small)
open SignatureNativeKanGraphFactorization
  (nativeModel nativeAnchor nativeAnchorLeft nativeAnchorInto nativeAnchorInto_compose)

universe u

noncomputable section

private theorem mapBox_square {E F G I A B C D : Context.{u}}
    {e : Map E A} {f : Map F B} {g : Map G C} {i : Map I D}
    {p : Map A B} {q : Map B D} {r : Map A C} {s : Map C D}
    (source : FamilyMap e f p) (right : FamilyMap f i q) (left : FamilyMap e g r) (target : FamilyMap g i s)
    (indices : p.thenMap q = r.thenMap s) (values : source.value.thenMap right.value = left.value.thenMap target.value)
    {d : Nat} (box : Box e d) : right.mapBox (source.mapBox box) = target.mapBox (left.mapBox box) :=
  Box.ext_components (congrArg (fun m => m.apply box.parameter) indices) rfl
    (congrArg (fun m => m.apply box.cap) values)
    (fun sub active _ => congrArg (fun m => m.apply (box.side.value sub active)) values)

private theorem preserves_fill {E F A B : Context.{u}} {e : Map E A} {f : Map F B} {b : Map A B}
    (move : FamilyMap e f b) (K : Kan Cofibrations.original e) (L : Kan Cofibrations.original f)
    (preserves : move.Preserves K L) {d : Nat} (box : Box e d) (allowed : Cofibrations.original.allows box.extent) :
    move.value.apply (K.cchmFilling.fill box allowed) = L.cchmFilling.fill (move.mapBox box) allowed :=
  (preserves box.fillingBox (Cofibrations.original.union ⟨.literal 0 false, rfl⟩ (Cofibrations.original.pull allowed BoundSides.CubeSub.weaken))).trans
    (L.compose_equal (move.mapBox_filling box) _ _)

section Original

variable {host nextHost : Host.{u}} {scope nextScope : Scope.{u}}
  (old : PrefixRead host scope) (next : PrefixRead nextHost nextScope)
  {S T A B : Context.{u}} {sourceOver : Map S A} {targetOver : Map T B} {change : Map A B}
  (move : FamilyMap sourceOver targetOver change)
  (sourceKan : Kan Cofibrations.original sourceOver) (targetKan : Kan Cofibrations.original targetOver)
  {base : Map scope.total nextScope.total} (lexical : FamilyMap (data old).over (data next).over base)
  {uBase : Map scope.total A} {vBase : Map nextScope.total B}
  (uChart : FamilyMap (data old).over sourceOver uBase)
  (vChart : FamilyMap (data next).over targetOver vBase)
  (onBase : uBase.thenMap change = base.thenMap vBase)
  (onTotal : uChart.value.thenMap move.value = lexical.value.thenMap vChart.value)
  (sourceChosen : uChart.Preserves (ambient old) sourceKan)
  (targetChosen : vChart.Preserves (ambient next) targetKan)
  (keeps : (selected old).thenMap lexical.value = (tensor (Map.identityMap FilledWedge.{u}) base).thenMap (selected next))

include onBase onTotal sourceChosen targetChosen keeps in
/-- A strict checked arrow gives the exact full-filler comparison at
    the physical images of its two original J requests. -/
theorem original_fill (order : Bool) {d : Nat} (p : scope.total.At d) :
    move.value.apply (sourceKan.cchmFilling.fill (uChart.mapBox (ambientBox old order p)) (ambientAllowed old order p)) =
      targetKan.cchmFilling.fill (move.mapBox (uChart.mapBox (ambientBox old order p))) (ambientAllowed old order p) := by
  obtain ⟨wedge, results⟩ := (selected_iff old next base lexical.value).mp keeps
  let oldBox := ambientBox old order p
  let newBox := ambientBox next order (base.apply p)
  let oldAllowed := ambientAllowed old order p
  let newAllowed := ambientAllowed next order (base.apply p)
  have request : lexical.mapBox oldBox = newBox :=
    ambientBox_map old next lexical (reads_of_wedge old next lexical wedge) order p
  have boxSquare : move.mapBox (uChart.mapBox oldBox) = vChart.mapBox newBox :=
    (mapBox_square uChart move lexical vChart onBase onTotal oldBox).trans (congrArg vChart.mapBox request)
  have chosenResult : lexical.value.apply (ambientRead old order p) =
      (ambient next).compose (lexical.mapBox oldBox) oldAllowed :=
    (results order p).trans ((ambient next).compose_equal request oldAllowed newAllowed).symm
  have fill := (map_fill old lexical (ambient next) order p chosenResult).trans
    ((ambient next).cchmFilling.fill_equal request oldAllowed newAllowed)
  exact (congrArg move.value.apply (preserves_fill uChart (ambient old) sourceKan sourceChosen oldBox oldAllowed)).symm.trans
    ((congrArg (fun m => m.apply ((ambient old).cchmFilling.fill oldBox oldAllowed)) onTotal).trans
     ((congrArg vChart.value.apply fill).trans
       ((preserves_fill vChart (ambient next) targetKan targetChosen newBox newAllowed).trans
         (targetKan.cchmFilling.fill_equal boxSquare.symm newAllowed oldAllowed))))

end Original

section Anchor

variable {host oldHost nextHost : Host.{u}} {scope oldScope nextScope : Scope.{u}}
  (anchor : PrefixRead host scope) (old : PrefixRead oldHost oldScope) (next : PrefixRead nextHost nextScope)
  {S T A B : Context.{u}} {sourceOver : Map S A} {targetOver : Map T B} {change : Map A B}
  (move : FamilyMap sourceOver targetOver change)
  (sourceKan : Kan Cofibrations.original sourceOver) (targetKan : Kan Cofibrations.original targetOver)
  (smallS : Small.{u} S) (smallT : Small.{u} T)

private abbrev anchorPhysical := nativeAnchor move sourceKan smallS smallT
private abbrev factorPhysical := nativeModel move sourceKan targetKan smallS smallT
private abbrev leftPhysical := nativeAnchorLeft move sourceKan smallS smallT
private abbrev intoPhysical := nativeAnchorInto move sourceKan targetKan smallS smallT

variable {baseLeft : Map scope.total oldScope.total} {baseNext : Map scope.total nextScope.total}
  (left : FamilyMap (data anchor).over (data old).over baseLeft)
  (into : FamilyMap (data anchor).over (data next).over baseNext)
  {fromAnchor : Map scope.total A} {fromOld : Map oldScope.total A} {fromNext : Map nextScope.total A}
  (anchorChart : FamilyMap (data anchor).over (anchorPhysical move sourceKan smallS smallT).family.projection fromAnchor)
  (oldChart : FamilyMap (data old).over sourceOver fromOld)
  (nextChart : FamilyMap (data next).over (factorPhysical move sourceKan targetKan smallS smallT).family.projection fromNext)
  (leftBase : fromAnchor = baseLeft.thenMap fromOld)
  (intoBase : fromAnchor = baseNext.thenMap fromNext)
  (leftTotal : anchorChart.value.thenMap (leftPhysical move sourceKan smallS smallT).value =
    left.value.thenMap oldChart.value)
  (intoTotal : anchorChart.value.thenMap (intoPhysical move sourceKan targetKan smallS smallT).value =
    into.value.thenMap nextChart.value)
  (anchorChosen : anchorChart.Preserves (ambient anchor) (anchorPhysical move sourceKan smallS smallT).kan)
  (nextChosen : nextChart.Preserves (ambient next) (factorPhysical move sourceKan targetKan smallS smallT).kan)
  (nextInjective : ∀ d, Function.Injective (@nextChart.value.apply d))
  (leftWedge : (wedgeMap anchor).thenMap left.value =
    (tensor (Map.identityMap Wedge.{u}) baseLeft).thenMap (wedgeMap old))
  (intoWedge : (wedgeMap anchor).thenMap into.value =
    (tensor (Map.identityMap Wedge.{u}) baseNext).thenMap (wedgeMap next))
  (known : ∀ order {d} (p : oldScope.total.At d),
    move.value.apply (sourceKan.cchmFilling.fill (oldChart.mapBox (ambientBox old order p)) (ambientAllowed old order p)) =
      targetKan.cchmFilling.fill (move.mapBox (oldChart.mapBox (ambientBox old order p))) (ambientAllowed old order p))

include leftBase intoBase leftTotal intoTotal anchorChosen nextChosen nextInjective leftWedge intoWedge known in
/-- Selection survives passing from the one-sided anchor to the graph
    completion, using only the original checked computations. -/
theorem into_selected :
    (selected anchor).thenMap into.value =
      (tensor (Map.identityMap FilledWedge.{u}) baseNext).thenMap (selected next) := by
  refine (selected_iff anchor next baseNext into.value).mpr ⟨intoWedge, ?_⟩
  intro order d p
  let box := ambientBox anchor order p
  let leftBox := ambientBox old order (baseLeft.apply p)
  let nextBox := ambientBox next order (baseNext.apply p)
  let allowed := ambientAllowed anchor order p
  let leftAllowed := ambientAllowed old order (baseLeft.apply p)
  let nextAllowed := ambientAllowed next order (baseNext.apply p)
  let physicalBox := anchorChart.mapBox box
  let aLeft := leftPhysical move sourceKan smallS smallT
  let aInto := intoPhysical move sourceKan targetKan smallS smallT
  let factor := factorPhysical move sourceKan targetKan smallS smallT
  have leftRequest : aLeft.mapBox physicalBox = oldChart.mapBox leftBox :=
    (mapBox_square anchorChart aLeft left oldChart leftBase leftTotal box).trans
      (congrArg oldChart.mapBox (ambientBox_map anchor old left (reads_of_wedge anchor old left leftWedge) order p))
  have nextRequest : aInto.mapBox physicalBox = nextChart.mapBox nextBox :=
    (mapBox_square anchorChart aInto into nextChart intoBase intoTotal box).trans
      (congrArg nextChart.mapBox (ambientBox_map anchor next into (reads_of_wedge anchor next into intoWedge) order p))
  have physicalKnown : move.value.apply (sourceKan.cchmFilling.fill (aLeft.mapBox physicalBox) allowed) =
      targetKan.cchmFilling.fill (move.mapBox (aLeft.mapBox physicalBox)) allowed :=
    (congrArg move.value.apply (sourceKan.cchmFilling.fill_equal leftRequest allowed leftAllowed)).trans
      ((known order (baseLeft.apply p)).trans
        (targetKan.cchmFilling.fill_equal (congrArg move.mapBox leftRequest.symm) leftAllowed allowed))
  have preserved := nativeAnchorInto_compose move sourceKan targetKan smallS smallT physicalBox allowed physicalKnown
  apply nextInjective ((d+1)+1)
  exact (congrArg (fun m => m.apply (ambientRead anchor order p)) intoTotal).symm.trans
    ((congrArg aInto.value.apply (anchorChosen box allowed)).trans (preserved.trans
      ((factor.kan.compose_equal nextRequest allowed nextAllowed).trans (nextChosen nextBox nextAllowed).symm)))

end Anchor
end
end NatCubical.Glue.Sections.SignatureNativeTorusAnchoredSelection
