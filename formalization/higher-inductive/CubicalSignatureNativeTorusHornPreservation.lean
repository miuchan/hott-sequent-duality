import CubicalSignatureNativeCheckedTorusWedgeAgreement
import CubicalPresheafPathBaseChange
import CubicalSignatureNativeCheckedTorusRecordedArrows

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornPreservation

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open BasedIdentity (PointedFamily PointedMap MotiveMap)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient loop loop_end basedArgument filler)
open SignatureNativeTorusJTransport (OriginalReads loopName)

universe u

noncomputable section

section PathFamily

variable {A B P Q E F : Context.{u}} {newOver : Map E A} {oldOver : Map F B}
    {change : Map A B} {parameters : Map P Q} (move : FamilyMap newOver oldOver change)
    (source : PathLine P newOver) (target : PathLine Q oldOver)

/-- Transport a whole path family along the parameter and ambient maps. -/
structure PathLineMap : Prop where
  line : ∀ {d} (p : P.At d), change.apply (source.line p) = target.line (parameters.apply p)
  endpoint : ∀ side {d} (p : P.At d),
    move.value.apply ((source.endpoint side).apply p) = (target.endpoint side).apply (parameters.apply p)

variable (exactLine : PathLineMap (parameters := parameters) move source target)

/-- The path value over each parameter is the image of its entire cube. -/
def mapPaths : FamilyMap source.displayed.projection target.displayed.projection parameters where
  value := ⟨fun p => ⟨parameters.apply p.1, {
      value := move.value.apply p.2.value
      atLine := (move.over p.2.value).trans ((congrArg change.apply p.2.atLine).trans (exactLine.line p.1))
      endpoint side := (move.value.natural p.2.value (CubeSub.close side)).trans
        ((congrArg move.value.apply (p.2.endpoint side)).trans (exactLine.endpoint side p.1)) }⟩,
    fun p sub => Sigma.ext (parameters.natural p.1 sub)
      (PathLine.Member.heq_value (parameters.natural p.1 sub) (move.value.natural p.2.value sub.lift))⟩
  over _ := rfl

/-- Assembly of the enlarged ambient box commutes with the full path map. -/
theorem compositionBox_map {d : Nat} (box : Box source.displayed.projection d) :
    move.mapBox (source.compositionBox box) = target.compositionBox ((mapPaths move source target exactLine).mapBox box) := by
  let mapped := (mapPaths move source target exactLine).mapBox box
  apply Box.ext_components
  · change change.apply (A.restrict (source.line box.parameter) (swapFresh d)) =
      B.restrict (target.line (parameters.apply box.parameter)) (swapFresh d)
    exact (change.natural (source.line box.parameter) (swapFresh d)).symm.trans
      (congrArg (fun parameter => B.restrict parameter (swapFresh d)) (exactLine.line box.parameter))
  · rfl
  · rfl
  · intro e sub before after
    change move.value.apply ((source.compositionBox box).side.value sub before) =
      (target.compositionBox mapped).side.value sub after
    have onEndpoint (which : Bool) (active : (Extent.newest d which).holds sub) :
        move.value.apply ((source.compositionBox box).side.value sub before) =
          (target.compositionBox mapped).side.value sub after := by
      rw [source.compositionBox_side_atEndpoint box which sub active before,
        target.compositionBox_side_atEndpoint mapped which sub active after]
      exact (move.value.natural ((source.endpoint which).apply box.parameter) (exteriorMap sub).lift).symm.trans
        (congrArg (fun value => F.restrict value (exteriorMap sub).lift) (exactLine.endpoint which box.parameter))
    rcases before with (zero | one) | given
    · exact onEndpoint false zero
    · exact onEndpoint true one
    · have active : (source.compositionBox box).extent.holds sub := .inr given
      exact (congrArg move.value.apply (source.compositionBox_side_atGiven box sub given active)).trans
        ((move.value.natural (box.side.value (exteriorMap sub) given).2.value
          (FibreAxes.specializePath (sub 0))).symm.trans
          (target.compositionBox_side_atGiven mapped sub given after).symm)

/-- An ambient map preserving chosen Kan also preserves chosen Kan
    on these path families, with no Cartesian hypothesis. -/
theorem pathKan_preserves {newKan : Kan Cofibrations.original newOver} {oldKan : Kan Cofibrations.original oldOver}
    (preserves : move.Preserves newKan oldKan) :
    (mapPaths move source target exactLine).Preserves (source.kan newKan) (target.kan oldKan) := by
  intro d box allowed
  let mapped := (mapPaths move source target exactLine).mapBox box
  have sameParameter := (mapPaths move source target exactLine).mapBox_upper box
  apply Sigma.ext sameParameter
  apply PathLine.Member.heq_value sameParameter
  exact (preserves (source.compositionBox box) (source.compositionBox_allowed box allowed)).trans
    (oldKan.compose_equal (compositionBox_map move source target exactLine box)
      (source.compositionBox_allowed box allowed) (target.compositionBox_allowed mapped allowed))

end PathFamily

section WholeHorn

variable {A B : Context.{u}} {source : PointedFamily.{u+1,u+1} A} {target : PointedFamily.{u+1,u+1} B}
  {change : Map A B} (move : PointedMap source target change)
  (sourceMethod : RelativeMapHomotopy (Map.identityMap A) source.over)
  (targetMethod : RelativeMapHomotopy (Map.identityMap B) target.over)
  (sourceEnd : (sourceMethod.atEnd true).value = source.point)
  (targetEnd : (targetMethod.atEnd true).value = target.point)
  {sourceKan : Kan Cofibrations.original source.over} {targetKan : Kan Cofibrations.original target.over}
  (preserves : move.values.Preserves sourceKan targetKan)
  (method : ∀ {d} (p : A.At d), move.values.value.apply (sourceMethod.line p) = targetMethod.line (change.apply p))

open SignatureNativeTorusMotiveFiller (line motive square)

include method in
private theorem preserveLine : PathLineMap (parameters := move.basedMap) move.values (line source sourceMethod) (line target targetMethod) where
  line p := (change.natural p.parameter CubeSub.weaken).symm
  endpoint side := by
    intro d p
    cases side
    · exact (move.values.value.natural (sourceMethod.line p.parameter) (CubeSub.close false)).symm.trans
        (congrArg (fun value => target.total.restrict value (CubeSub.close false)) (method p.parameter))
    · exact (move.values.value.natural p.path (CubeSub.close true)).symm

private def preserveMotive :
    MotiveMap move (motive source sourceMethod sourceEnd sourceKan)
      (motive target targetMethod targetEnd targetKan) where
  values := mapPaths move.values (line source sourceMethod) (line target targetMethod) (preserveLine move sourceMethod targetMethod method)
  preserves := pathKan_preserves move.values (line source sourceMethod) (line target targetMethod)
    (preserveLine move sourceMethod targetMethod method) preserves
  method p := Sigma.ext (move.refl p) (PathLine.Member.heq_value (move.refl p) (method p))

include preserves method in
/-- The ambient morphism preserves the entire selected J square,
    including its independent filling and path axes. -/
theorem square_preserves {d : Nat} (input : source.Based d) :
    move.values.value.apply (square source sourceMethod sourceEnd sourceKan input) =
      square target targetMethod targetEnd targetKan (move.basedMap.apply input) := by
  unfold square
  refine (move.values.value.natural _ (swapFresh d)).symm.trans ?_
  exact congrArg (fun chosen : (motive target targetMethod targetEnd targetKan).total.At (d+1) =>
    target.total.restrict chosen.2.value (swapFresh d))
    ((preserveMotive move sourceMethod targetMethod sourceEnd targetEnd preserves method).filler input)

end WholeHorn

section Checked

variable {oldHost nextHost : Host.{u}} {oldScope nextScope : Scope.{u}}
  (old : PrefixRead oldHost oldScope) (next : PrefixRead nextHost nextScope)
  {change : Map oldScope.total nextScope.total}
  (move : FamilyMap (data old).over (data next).over change)
  (reads : OriginalReads old next (Map.identityMap oldScope.total) change move)
  (preserves : move.Preserves (ambient old) (ambient next))

private def pointed : PointedMap (data old) (data next) change :=
  ⟨move, fun parameter => congrArg (fun map => map.apply parameter) reads.point⟩

include reads in
private theorem loop_value (side : Bool) {d : Nat} (p : oldScope.total.At d) :
    move.value.apply ((loop old side).line p) = (loop next side).line (change.apply p) :=
  congrArg (fun map => map.apply p) (reads.loops side)

private theorem based_argument (side : Bool) {d : Nat} (p : oldScope.total.At d) :
    (pointed old next move reads).basedMap.apply (basedArgument old side p) =
      basedArgument next side (change.apply p) :=
  PointedFamily.Based.equal rfl (loop_value old next move reads (!side) p)

include reads preserves in
/-- Preserve the checker-selected full two-wall horn in either of
    the original written composition orders. -/
theorem filler_preserves (side : Bool) {d : Nat} (p : oldScope.total.At d) :
    move.value.apply (filler old side p).value = (filler next side (change.apply p)).value :=
  (square_preserves (pointed old next move reads) (loop old side) (loop next side)
    (loop_end old side true) (loop_end next side true) preserves
    (fun p => loop_value old next move reads side p) (basedArgument old side p)).trans
    (congrArg (SignatureNativeTorusMotiveFiller.square (data next) (loop next side) (loop_end next side true) (ambient next))
      (based_argument old next move reads side p))

include reads preserves in
/-- Read either signed filling end after transporting the full horn. -/
theorem signed_filler_preserves (order side : Bool) {d : Nat} (p : oldScope.total.At d) :
    move.value.apply ((data old).total.restrict (filler old order p).value (CubeSub.close side)) =
      (data next).total.restrict (filler next order (change.apply p)).value (CubeSub.close side) :=
  (move.value.natural (filler old order p).value (CubeSub.close side)).symm.trans
    (congrArg (fun cube => (data next).total.restrict cube (CubeSub.close side))
      (filler_preserves old next move reads preserves order p))

open SignatureNativeTorusActualMotive (CheckedComposition emitted_value)
open SignatureNativeTorusSquareDecode (readLoop)

include reads preserves in
/-- The actual emitted composite for either written order agrees
    after decoding along the preserving displayed map. -/
theorem emitted_preserves {oldConverts : SignatureNativeTorusCompositeSource.Reflexive oldHost}
    {nextConverts : SignatureNativeTorusCompositeSource.Reflexive nextHost}
    {side : Bool} (first : CheckedComposition old oldConverts side)
    (second : CheckedComposition next nextConverts side) {d : Nat} (p : oldScope.total.At d) :
    move.value.apply (readLoop old first.output p) = readLoop next second.output (change.apply p) :=
  (congrArg move.value.apply (emitted_value old side oldConverts first.call first.output first.returned p)).trans
    ((signed_filler_preserves old next move reads preserves side true p).trans
      (emitted_value next side nextConverts second.call second.output second.returned (change.apply p)).symm)

end Checked

section Wedge

open SignatureNativePrefixRelativeMapSpaces (tensor snd)
open SignatureNativePrefixLoopAttachment (Loop maps_iff names vertex mapAlong mapAlong_line mapAlong_point)
open SignatureNativeWedgeAttachmentMaps (readLoop readLoop_point wedgeName wedgeName_read wedge_natural)
open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativeCodeLineGeometry (cylinderMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

variable {A B E F : Context.{u}} {over : Map E A} {target : Map F B}
  (old : FamilyMap (snd Wedge.{u} A) over (Map.identityMap A))
  (next : FamilyMap (snd Wedge.{u} B) target (Map.identityMap B))
  (base : Map A B) (move : Map E F)
  (reads : ∀ side, (readLoop old side).pathMap.thenMap (applyPaths move) =
    base.thenMap (readLoop next side).pathMap)

include reads in
private theorem wedge_natural_from_loops :
    old.value.thenMap move = (tensor (Map.identityMap Wedge.{u}) base).thenMap next.value := by
  have agrees (side : Bool) : (readLoop old side).name.value.thenMap move =
      (mapAlong base).value.thenMap (readLoop next side).name.value :=
    (maps_iff base move (readLoop old side) (readLoop next side)).mpr (reads side)
  have point : (readLoop old false).point.thenMap move = base.thenMap (readLoop next false).point :=
    (congrArg (fun m => m.thenMap move) (readLoop old false).name_point).symm.trans
      ((congrArg (vertex A).thenMap (agrees false)).trans
        ((congrArg (fun m => m.thenMap (readLoop next false).name.value) (mapAlong_point base)).trans
          (congrArg base.thenMap (readLoop next false).name_point)))
  have lines (side : Bool) : (readLoop old side).line.thenMap move = (cylinderMap base).thenMap (readLoop next side).line :=
    (congrArg (fun m => m.thenMap move) (readLoop old side).name_line).symm.trans
      ((congrArg (names A).thenMap (agrees side)).trans
        ((congrArg (fun m => m.thenMap (readLoop next side).name.value) (mapAlong_line base)).trans
          (congrArg (cylinderMap base).thenMap (readLoop next side).name_line)))
  exact (congrArg (fun (m : FamilyMap (snd Wedge.{u} A) over (Map.identityMap A)) => m.value.thenMap move)
    (wedgeName_read old).symm).trans
      ((wedge_natural base move (readLoop old false) (readLoop old true) (readLoop_point old false true)
        (readLoop next false) (readLoop next true) (readLoop_point next false true) point (lines false) (lines true)).trans
        (congrArg (fun (m : FamilyMap (snd Wedge.{u} B) target (Map.identityMap B)) =>
          (tensor (Map.identityMap Wedge.{u}) base).thenMap m.value) (wedgeName_read next)))

end Wedge

section Named

open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusHornAttachment (Names FilledWedge)
open SignatureNativeTorusCheckedHornNames (selected selected_reads wedgeMap fillerMap)
open SignatureNativeCheckedTorusWedgeAgreement (lexicalWedge lexical_read_path)
open SignatureNativeTorusSquareCubeChart (fuseMap)
open SignatureNativeRawTorusProduct (Wedge geometricSquare)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (applyPaths)

variable {oldHost nextHost : Host.{u}} {oldScope nextScope : Scope.{u}}
  (old : PrefixRead oldHost oldScope) (next : PrefixRead nextHost nextScope)
  {change : Map oldScope.total nextScope.total}
  (move : FamilyMap (data old).over (data next).over change)
  (reads : OriginalReads old next (Map.identityMap oldScope.total) change move)
  (preserves : move.Preserves (ambient old) (ambient next))

include reads in
/-- The original point and complete loops preserve the entire
    wedge before any chosen operation is compared. -/
theorem wedge_preserves :
    (wedgeMap old).thenMap move.value = (tensor (Map.identityMap Wedge.{u}) change).thenMap (wedgeMap next) :=
  wedge_natural_from_loops (lexicalWedge old) (lexicalWedge next) change move.value (fun side =>
    (congrArg (fun name => name.thenMap (applyPaths move.value)) (lexical_read_path old side)).trans
      ((reads.loops side).trans (congrArg change.thenMap (lexical_read_path next side).symm)))

include reads preserves in
/-- Preserve the whole chosen horn attachment, including the original
    wedge and both independently selected method/argument orders. -/
theorem selected_preserves :
    (selected old).thenMap move.value =
      (tensor (Map.identityMap FilledWedge.{u}) change).thenMap (selected next) := by
  apply Names.map_ext
  · exact (congrArg (fun names => names.onWedge.thenMap move.value) (selected_reads old)).trans
      ((wedge_preserves old next move reads).trans
        (congrArg (fun names => (tensor (Map.identityMap _) change).thenMap names.onWedge) (selected_reads next)).symm)
  · intro side
    refine (congrArg (fun names => (names.onFiller side).thenMap move.value) (selected_reads old)).trans ?_
    refine Eq.trans ?_
      (congrArg (fun names => (tensor (Map.identityMap _) change).thenMap (names.onFiller side)) (selected_reads next)).symm
    apply Map.equal_of_apply_eq
    rintro d ⟨tick, p⟩
    have named (cube : (data old).total.At ((d+1)+1)) :
        (SignatureNativeTorusSquareCubeChart.name (data old).total cube).thenMap move.value =
          SignatureNativeTorusSquareCubeChart.name (data next).total (move.value.apply cube) :=
      congrArg (fuseMap 2 d).thenMap (nameMap_natural move.value cube)
    exact (congrArg (fun name => name.apply (geometricSquare.forward.apply tick, genericCube d))
      (named (filler old side p).value)).trans
        (congrArg (fun cube => (SignatureNativeTorusSquareCubeChart.name (data next).total cube).apply
          (geometricSquare.forward.apply tick, genericCube d)) (filler_preserves old next move reads preserves side p))

end Named

section Native

open SignatureNativeRawTorusProduct (Wedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeTorusCheckedHornNames (wedgeMap)

open SignatureNativePrefixCodeLineEndpointPaths (readSame)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeCheckedTorusFifthModels (actualChart checkedReader chosen_family)
open SignatureNativeCheckedTorusFifthCoherentTransport (family_exact nativeBoundary nativeMove localArrow original_reads)
open SignatureNativeCheckedTorusFifthStrict.Native (checked diagram)
open SignatureNativeCheckedTorusSynchronization (native_sync)
open SignatureNativeCheckedTorusLoops (familyArrow)
open SignatureNativeCheckedTorusRecordedArrows (PreservesHorns)

private theorem relabel_preserves {A B : Context.{u}} {F F' : Fibrant.{u+1,u} A} {G G' : Fibrant.{u+1,u} B}
    (first : F = F') (last : G = G') {change : Map A B}
    (native : FamilyMap F'.family.projection G'.family.projection change)
    (lexical : FamilyMap F.family.projection G.family.projection change)
    (reads : lexical.value = ((readSame first.symm).thenMap native.value).thenMap (readSame last))
    (preserves : native.Preserves F'.kan G'.kan) :
    lexical.Preserves F.kan G.kan := by
  cases first
  cases last
  have mapsEqual : lexical = native :=
    FamilyMap.equal_of_value_eq fun p => congrArg (fun map => map.apply p) reads
  rw [mapsEqual]
  intro d box allowed
  exact preserves box allowed

variable {B : Context.{u}} {P : Prefix B} {scope : Scope.{u}} (site : Site P.paths scope)
  (host : Host.{u}) (converts : Reflexive host)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

private abbrev models := (installed site host converts).models

private abbrev familyName (X : (models site host converts).Obj) :=
  family_exact (nativeBoundary site host converts X) (checkedReader site host converts)
    (actualChart site host converts X) (chosen_family site host converts X)

variable {X Y : (models site host converts).Obj} (f : (models site host converts).Hom X Y)

private abbrev lexicalMap := (diagram site host converts).family (X := X) (Y := Y) f

private abbrev readsAt :=
  original_reads (nativeMove site host converts f) (checkedReader site host converts)
    (actualChart site host converts X) (actualChart site host converts Y)
    (chosen_family site host converts X) (chosen_family site host converts Y)
    (native_sync site host converts X) (native_sync site host converts Y)

set_option maxHeartbeats 650000 in
/-- The original native four-model map preserves the entire checked
    wedge independently of how the two chosen J fillers are mapped. -/
theorem native_preserves_wedge :
    (wedgeMap (checked site host converts X).reader).thenMap (lexicalMap site host converts f).value =
      (tensor (Map.identityMap Wedge.{u}) ((diagram site host converts).base (X := X) (Y := Y) f)).thenMap
        (wedgeMap (checked site host converts Y).reader) :=
  wedge_preserves (checked site host converts X).reader (checked site host converts Y).reader
    (lexicalMap site host converts f) (readsAt site host converts f)

variable (preserves : (familyArrow site host converts f).value.Preserves
  (nativeBoundary site host converts X).family.kan (nativeBoundary site host converts Y).family.kan)

set_option maxHeartbeats 650000 in
include preserves in
/-- Chosen Kan preservation on the native display gives it on the
    same displayed families named in the local checked scopes. -/
theorem native_lexical_preserves :
    (lexicalMap site host converts f).Preserves (ambient (checked site host converts X).reader)
      (ambient (checked site host converts Y).reader) :=
  relabel_preserves (familyName site host converts X) (familyName site host converts Y)
    (familyArrow site host converts f).value (lexicalMap site host converts f) rfl preserves

set_option maxHeartbeats 650000 in
include preserves in
/-- The actual native four-model arrow preserves the whole selected
    horn seed whenever it preserves the chosen Kan operations. -/
theorem native_preserves_horns :
    PreservesHorns (checked site host converts X) (checked site host converts Y)
      ((diagram site host converts).base (X := X) (Y := Y) f) (lexicalMap site host converts f).value :=
  selected_preserves (checked site host converts X).reader (checked site host converts Y).reader
    (lexicalMap site host converts f) (readsAt site host converts f)
    (native_lexical_preserves site host converts f preserves)

end Native

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornPreservation
