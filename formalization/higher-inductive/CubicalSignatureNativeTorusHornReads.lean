import CubicalSignatureNativeCheckedTorusRecordedArrows

namespace NatCubical.Glue.Sections.SignatureNativeTorusHornReads

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead)
open SignatureNativeTorusCheckedFillers (data ambient loop basedArgument motive filler)
open SignatureNativeTorusMotiveFiller (line)
open SignatureNativeTorusCheckedHornNames (selected selected_reads wedgeMap fillerMap)
open SignatureNativeTorusHornAttachment (Names FilledWedge)
open SignatureNativePrefixRelativeMapSpaces (tensor)
open SignatureNativeRawTorusProduct (Wedge geometricSquare)
open SignatureNativeTorusSquareCubeChart (fuseMap read_name)

universe u

noncomputable section

variable {host : Host.{u}} {scope : Scope.{u}} (reader : PrefixRead host scope)

/-- The actual ambient composition request for one whole selected J horn.
    It retains both the original time and path coordinates. -/
def ambientBox (order : Bool) {d : Nat} (p : scope.total.At d) : Box (data reader).over ((d+1)+1) :=
  (line (data reader) (loop reader order)).compositionBox
    (((motive reader order).box (basedArgument reader order p)).fillingBox)

/-- The two clocks of a whole J computation remain generic at the
    identity probe. None of its three ambient walls covers that probe. -/
theorem ambientBox_not_full (order : Bool) {d : Nat} (p : scope.total.At d) :
    ¬ (ambientBox reader order p).extent.holds CubeSub.identity := by
  intro active
  rcases active with (lower | upper) | expanded
  · have impossible := (Extent.newest_holds false (CubeSub.identity : CubeSub ((d+1)+1) ((d+1)+1))).mp lower
    change false = true at impossible
    cases impossible
  · have impossible := (Extent.newest_holds true (CubeSub.identity : CubeSub ((d+1)+1) ((d+1)+1))).mp upper
    change false = true at impossible
    cases impossible
  · rcases expanded with time | impossible
    · have absent := (Extent.newest_holds false (CubeSub.weaken.thenDo
        (CubeSub.identity : CubeSub ((d+1)+1) ((d+1)+1)))).mp time
      change false = true at absent
      cases absent
    · exact Extent.empty_elim impossible

/-- In the relative path constructor, the new endpoint guard has a
    probe that is absent from pointwise composition. Coincident endpoint
    values leave this guard unchanged. -/
theorem relative_path_has_extra_face {A B H : Presheaf.{u+1}} {over : Map A B}
    (data : PathLine H over) {d : Nat} (box : Box data.displayed.projection d)
    (proper : ¬ box.extent.holds CubeSub.identity) :
    (data.compositionBox box).extent ≠ box.extent.pull CubeSub.weaken := by
  intro same
  have active : (data.compositionBox box).extent.holds (CubeSub.close false) :=
    .inl (.inl (Extent.newest_close_active d false))
  rw [same] at active
  apply proper
  change box.extent.holds (CubeSub.weaken.thenDo (CubeSub.close false)) at active
  exact (weaken_close d false) ▸ active

theorem ambientAllowed (order : Bool) {d : Nat} (p : scope.total.At d) :
    Cofibrations.original.allows (ambientBox reader order p).extent :=
  (line (data reader) (loop reader order)).compositionBox_allowed _
    (Cofibrations.original.union ⟨.literal 0 false, rfl⟩
      (Cofibrations.original.pull (Extent.empty_allowed d) CubeSub.weaken))

abbrev ambientRead (order : Bool) {d : Nat} (p : scope.total.At d) : (data reader).total.At ((d+1)+1) :=
  (ambient reader).compose (ambientBox reader order p) (ambientAllowed reader order p)

theorem filler_reads (order : Bool) {d : Nat} (p : scope.total.At d) :
    (filler reader order p).value = (data reader).total.restrict (ambientRead reader order p) (swapFresh d) := rfl

variable {nextHost : Host.{u}} {nextScope : Scope.{u}} (next : PrefixRead nextHost nextScope)
  (base : Map scope.total nextScope.total) (move : Map (data reader).total (data next).total)

private theorem twice {F : Presheaf.{u+1}} {d : Nat} (cube : F.At ((d+1)+1)) :
    F.restrict (F.restrict cube (swapFresh d)) (swapFresh d) = cube := by
  have swap : (swapFresh d).thenDo (swapFresh d) = CubeSub.identity := by
    funext coordinate
    exact Fin.cases rfl (Fin.cases rfl (fun _ => rfl)) coordinate
  rw [F.compose, swap, F.identity]

private theorem filler_iff (order : Bool) {d : Nat} (p : scope.total.At d) :
    move.apply (filler reader order p).value = (filler next order (base.apply p)).value ↔
      move.apply (ambientRead reader order p) = ambientRead next order (base.apply p) := by
  rw [filler_reads, filler_reads, ← move.natural]
  constructor
  · intro same
    exact (twice _).symm.trans
      ((congrArg (fun cube => (data next).total.restrict cube (swapFresh d)) same).trans (twice _))
  · exact congrArg (fun cube => (data next).total.restrict cube (swapFresh d))

theorem filler_generic (order : Bool) {d : Nat} (p : scope.total.At d) :
    (fillerMap reader order).apply
      (geometricSquare.{u}.backward.apply ⟨SignatureNativeTorusSquareCubeChart.tickName 2 d⟩,
        scope.total.restrict p (SignatureNativeUniverseCotensors.clocks d 2)) =
    (filler reader order p).value := by
  let sub := SignatureNativeUniverseCotensors.clocks d 2
  let tick := (⟨SignatureNativeTorusSquareCubeChart.tickName 2 d⟩ :
    SignatureNativeTorusSquareCubeChart.ClockSquare.{u+1}.At (d+2))
  change (SignatureNativeTorusSquareCubeChart.name (data reader).total
    (filler reader order (scope.total.restrict p sub)).value).apply
      (geometricSquare.forward.apply (geometricSquare.backward.apply tick), genericCube (d+2)) = _
  refine (congrArg (fun header => (SignatureNativeTorusSquareCubeChart.name (data reader).total
    (filler reader order (scope.total.restrict p sub)).value).apply (header, genericCube (d+2)))
      (geometricSquare.{u}.forward_backward tick)).trans ?_
  have localName := SignatureNativeTorusSquareCubeChart.nameBlock_restrict (data reader).total
    (n := 2) (filler reader order p).value sub
  rw [SignatureNativeTorusSquareCubeChart.liftExterior_two,
    SignatureNativeTorusCheckedFillers.filler_natural] at localName
  exact (congrArg (fun name => name.apply (tick, genericCube (d+2))) localName).symm.trans
    (read_name (data reader).total (filler reader order p).value)

private theorem filler_names_iff (order : Bool) :
    (fillerMap reader order).thenMap move =
      (tensor (Map.identityMap _) base).thenMap (fillerMap next order) ↔
    ∀ {d} (p : scope.total.At d),
      move.apply (filler reader order p).value = (filler next order (base.apply p)).value := by
  constructor
  · intro same d p
    let tick := geometricSquare.{u}.backward.apply ⟨SignatureNativeTorusSquareCubeChart.tickName 2 d⟩
    let sub := SignatureNativeUniverseCotensors.clocks d 2
    exact (congrArg move.apply (filler_generic reader order p)).symm.trans
      ((congrArg (fun map => map.apply (tick, scope.total.restrict p sub)) same).trans
        ((congrArg (fun parameter => (fillerMap next order).apply (tick, parameter)) (base.natural p sub).symm).trans
          (filler_generic next order (base.apply p))))
  · intro exactFillers
    apply Map.equal_of_apply_eq
    rintro d ⟨tick, p⟩
    have natural := congrArg (fuseMap 2 d).thenMap (nameMap_natural move (filler reader order p).value)
    exact (congrArg (fun name => name.apply (geometricSquare.forward.apply tick, genericCube d)) natural).trans
        (congrArg (fun cube => (SignatureNativeTorusSquareCubeChart.name (data next).total cube).apply
          (geometricSquare.forward.apply tick, genericCube d)) (exactFillers p))

/-- Selection of the whole horn seed is equivalent to its original wedge
    and precisely the two families of expanded J-box composition reads. -/
theorem selected_iff :
    (selected reader).thenMap move = (tensor (Map.identityMap FilledWedge.{u}) base).thenMap (selected next) ↔
      (wedgeMap reader).thenMap move = (tensor (Map.identityMap Wedge.{u}) base).thenMap (wedgeMap next) ∧
        ∀ order {d} (p : scope.total.At d),
          move.apply (ambientRead reader order p) = ambientRead next order (base.apply p) := by
  have leftWedge := congrArg (fun names => names.onWedge.thenMap move) (selected_reads reader)
  have rightWedge := congrArg (fun names => (tensor (Map.identityMap _) base).thenMap names.onWedge) (selected_reads next)
  have leftFiller (order) := congrArg (fun names => (names.onFiller order).thenMap move) (selected_reads reader)
  have rightFiller (order) := congrArg (fun names => (tensor (Map.identityMap _) base).thenMap (names.onFiller order)) (selected_reads next)
  constructor
  · intro same
    refine ⟨leftWedge.symm.trans ((congrArg (Names.onWedge ∘ Names.read) same).trans rightWedge), ?_⟩
    intro order d p
    have full := (leftFiller order).symm.trans
      ((congrArg (fun map => (Names.read map).onFiller order) same).trans (rightFiller order))
    exact (filler_iff reader next base move order p).mp ((filler_names_iff reader next base move order).mp full p)
  · rintro ⟨wedge, reads⟩
    apply Names.map_ext
    · exact leftWedge.trans (wedge.trans rightWedge.symm)
    · intro order
      exact (leftFiller order).trans (((filler_names_iff reader next base move order).mpr (fun p =>
        (filler_iff reader next base move order p).mpr (reads order p))).trans (rightFiller order).symm)

variable {F : Presheaf.{u+1}} (first other : Map (data reader).total F)

private theorem filler_agree_iff (order : Bool) :
    (fillerMap reader order).thenMap first = (fillerMap reader order).thenMap other ↔
      ∀ {d} (p : scope.total.At d),
        first.apply (ambientRead reader order p) = other.apply (ambientRead reader order p) := by
  constructor
  · intro agree d p
    let tick := geometricSquare.{u}.backward.apply ⟨SignatureNativeTorusSquareCubeChart.tickName 2 d⟩
    let sub := SignatureNativeUniverseCotensors.clocks d 2
    have fill := (congrArg first.apply (filler_generic reader order p)).symm.trans
      ((congrArg (fun map => map.apply (tick, scope.total.restrict p sub)) agree).trans
        (congrArg other.apply (filler_generic reader order p)))
    rw [filler_reads, ← first.natural, ← other.natural] at fill
    exact (twice _).symm.trans ((congrArg (fun cube => F.restrict cube (swapFresh d)) fill).trans (twice _))
  · intro agree
    apply Map.equal_of_apply_eq
    rintro d ⟨tick, p⟩
    let fill := (filler reader order p).value
    have same : first.apply fill = other.apply fill := by
      change first.apply (filler reader order p).value = other.apply (filler reader order p).value
      rw [filler_reads, ← first.natural, ← other.natural, agree p]
    have firstName := congrArg (fuseMap 2 d).thenMap (nameMap_natural first fill)
    have otherName := congrArg (fuseMap 2 d).thenMap (nameMap_natural other fill)
    have exactNames := firstName.trans
      ((congrArg (SignatureNativeTorusSquareCubeChart.name F) same).trans otherName.symm)
    exact congrArg (fun name => name.apply (geometricSquare.forward.apply tick, genericCube d)) exactNames

/-- Two observations of the same selected seed agree when their
    observations of its wedge and those two expanded J-box outputs agree. -/
theorem agree_iff :
    (selected reader).thenMap first = (selected reader).thenMap other ↔
      (wedgeMap reader).thenMap first = (wedgeMap reader).thenMap other ∧
        ∀ order {d} (p : scope.total.At d),
          first.apply (ambientRead reader order p) = other.apply (ambientRead reader order p) := by
  have wedge (f : Map (data reader).total F) :=
    congrArg (fun names => names.onWedge.thenMap f) (selected_reads reader)
  have fill (f : Map (data reader).total F) (order : Bool) :=
    congrArg (fun names => (names.onFiller order).thenMap f) (selected_reads reader)
  constructor
  · intro agree
    refine ⟨(wedge first).symm.trans ((congrArg (Names.onWedge ∘ Names.read) agree).trans (wedge other)), ?_⟩
    intro order d p
    exact (filler_agree_iff reader first other order).mp ((fill first order).symm.trans
      ((congrArg (fun map => (Names.read map).onFiller order) agree).trans (fill other order))) p
  · rintro ⟨sameWedge, sameFill⟩
    apply Names.map_ext
    · exact (wedge first).trans (sameWedge.trans (wedge other).symm)
    · intro order
      exact (fill first order).trans (((filler_agree_iff reader first other order).mpr
        (sameFill order)).trans (fill other order).symm)

end
end NatCubical.Glue.Sections.SignatureNativeTorusHornReads
