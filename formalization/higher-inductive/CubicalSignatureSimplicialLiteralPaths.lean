import CubicalSignatureSimplicialProductRealization
import CubicalSignatureSimplicialNamedHomotopyFibre

namespace NatCubical.Glue.Sections.SignatureSimplicialLiteralPaths

open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofNerves.Nerve
  (OrdinalMap constantTime)
open SignatureSimplicialRealization (Simplicial)
open SignatureSimplicialMappingObject (exponent product curry)
open SignatureSimplicialProductRealization (pair diagonal snd)
open SignatureSimplicialBoundaryProductLifting (relativeTarget relativeTest readBoundary)
open SignatureSimplicialFibrantTests (relativeFibrant composeKan)
open SignatureSimplicialHornGridAttachment (basicProducts)
open SignatureSimplicialFibrantReduction (nativeRealization)
open SignatureSimplicialKanHomotopyCategory (KanComplex)
open SignatureSimplicialFiltrationLifting (Square)

universe u
noncomputable section

private abbrev interval : Simplicial.{u} := SignatureBisimplicialSkeletalAttachment.representable 1
private abbrev ends : Simplicial.{u} := SignatureBisimplicialSkeletalAttachment.boundary 1

variable (K : Simplicial.{u})

/-- The literal simplicial path object with a copy of the whole
    interval in every generalized simplex. -/
abbrev paths := exponent interval K

private def endTime {n : Nat} (side : Bool) : ends.grade n :=
  ⟨⟨constantTime _ side⟩, by
    intro onto
    obtain ⟨i, impossible⟩ := onto (if side then 0 else 1)
    have value := congrArg Fin.val impossible
    cases side <;> contradiction⟩

private def sign {n : Nat} (time : ends.grade n) : Bool :=
  decide ((time.val.down.value 0).val = 1)

private theorem atSign {n : Nat} (time : ends.grade n) :
    time.val.down = constantTime n (sign time) := by
  apply SignatureSimplicialOrdinals.ext
  intro i
  have constant : time.val.down.value i = time.val.down.value 0 := by
    by_cases same : time.val.down.value i = time.val.down.value 0
    · exact same
    · exfalso
      apply time.property
      intro j
      have covers : j = time.val.down.value i ∨ j = time.val.down.value 0 := by
        have a := (time.val.down.value i).isLt
        have b := (time.val.down.value 0).isLt
        have c := j.isLt
        have distinct : (time.val.down.value i).val ≠ (time.val.down.value 0).val :=
          fun equal => same (Fin.ext equal)
        by_cases hits : j.val = (time.val.down.value i).val
        · exact Or.inl (Fin.ext hits)
        · right
          apply Fin.ext
          omega
      exact covers.elim (fun read => ⟨i, read.symm⟩) (fun read => ⟨0, read.symm⟩)
  rw [constant]
  apply Fin.ext
  unfold sign constantTime
  by_cases high : (time.val.down.value 0).val = 1
  · simp [high]
  · have bounded := (time.val.down.value 0).isLt
    have low : (time.val.down.value 0).val = 0 := by omega
    simp [low]

/-- A simplex in the boundary of the interval is constant at one
    of its actual signed vertices. -/
theorem boundaryOne_constant {n : Nat} (time : ends.grade n) :
    ∃ side : Bool, time.val.down = constantTime n side :=
  ⟨sign time, atSign time⟩

/-- The named signed vertex in the boundary, including its degeneracies. -/
abbrev boundaryOneEndpoint {n : Nat} (side : Bool) : ends.grade n :=
  endTime side

abbrev boundaryOneSide {n : Nat} (time : ends.grade n) := sign time

theorem boundaryOne_time {n : Nat} (time : ends.grade n) :
    time.val.down = constantTime n (boundaryOneSide time) := atSign time

private theorem signRestrict {m n : Nat} (a : OrdinalMap m n) (time : ends.grade n) :
    sign (ends.restrict a time) = sign time := by
  have atZero := congrArg (fun t : OrdinalMap n 1 => (t.value (a.value 0)).val) (atSign time)
  change decide ((time.val.down.value (a.value 0)).val = 1) = sign time
  rw [atZero]
  cases sign time <;> simp [constantTime]

private theorem signEnd {n : Nat} (side : Bool) : sign (endTime (n := n) side) = side := by
  cases side <;> rfl

theorem boundaryOneSide_restrict {m n : Nat} (a : OrdinalMap m n) (time : ends.grade n) :
    boundaryOneSide (ends.restrict a time) = boundaryOneSide time :=
  signRestrict a time

theorem boundaryOneSide_name {n : Nat} (side : Bool) : boundaryOneSide (boundaryOneEndpoint (n := n) side) = side :=
  signEnd side

private def endpoint (side : Bool) : Simplicial.Map (paths K) K :=
  ⟨fun {n} path => path.apply (⟨constantTime n side⟩, ⟨OrdinalMap.identity n⟩),
    fun shape path => path.natural shape (⟨constantTime _ side⟩, ⟨OrdinalMap.identity _⟩)⟩

/-- Read both actual endpoints of the literal path. -/
def endpointPair : Simplicial.Map (paths K) (product K K) :=
  pair (endpoint K false) (endpoint K true)

private def boundaryPair : Simplicial.Map (exponent ends K) (product K K) where
  apply {n} wall := (wall.apply (endTime false, ⟨OrdinalMap.identity n⟩),
    wall.apply (endTime true, ⟨OrdinalMap.identity n⟩))
  natural shape wall := Prod.ext (wall.natural shape (endTime false, ⟨OrdinalMap.identity _⟩))
    (wall.natural shape (endTime true, ⟨OrdinalMap.identity _⟩))

private def select {T : Type u} (x : T × T) : Bool → T
  | false => x.1
  | true => x.2

private def boundaryName : Simplicial.Map (product K K) (exponent ends K) where
  apply x :=
    ⟨fun p => K.restrict p.2.down (select x (sign p.1)), fun a p => by
      change K.restrict (a.comp p.2.down) (select x (sign (ends.restrict a p.1))) =
        K.restrict a (K.restrict p.2.down (select x (sign p.1)))
      rw [signRestrict]
      exact (K.comp a p.2.down (select x (sign p.1))).symm⟩
  natural a x := by
    apply Simplicial.Map.ext
    intro d p
    change K.restrict p.2.down (select ((product K K).restrict a x) (sign p.1)) =
      K.restrict (p.2.down.comp a) (select x (sign p.1))
    cases sign p.1 with
    | false => exact K.comp p.2.down a x.1
    | true => exact K.comp p.2.down a x.2

private theorem boundaryName_read :
    (boundaryName K).thenMap (boundaryPair K) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n x
  exact Prod.ext (K.ident x.1) (K.ident x.2)

private theorem boundaryRead_name :
    (boundaryPair K).thenMap (boundaryName K) = Simplicial.Map.identity _ := by
  apply Simplicial.Map.ext
  intro n wall
  apply Simplicial.Map.ext
  intro rank p
  have side : (ends.restrict p.2.down (endTime (n := n) (sign p.1))) = p.1 :=
    Subtype.ext (congrArg ULift.up (atSign p.1).symm)
  have evaluated : K.restrict p.2.down (select ((boundaryPair K).apply wall) (sign p.1)) =
      K.restrict p.2.down (wall.apply (endTime (n := n) (sign p.1), ⟨OrdinalMap.identity n⟩)) := by
    cases sign p.1 <;> rfl
  exact evaluated.trans ((wall.natural p.2.down _).symm.trans
    (congrArg (fun x => wall.apply (x, p.2)) side))

private abbrev relative := relativeTarget 1 (Simplicial.point K)

private def relativeRead : Simplicial.Map (relative K) (product K K) :=
  (readBoundary 1 (Simplicial.point K)).thenMap (boundaryPair K)

private def relativeName : Simplicial.Map (product K K) (relative K) where
  apply x := ⟨((boundaryName K).apply x, Simplicial.point _),
    Simplicial.Map.ext (fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _))⟩
  natural a x := Subtype.ext (Prod.ext ((boundaryName K).natural a x) rfl)

private def relativeInverse : Inverse (E := Simplicial.category) (relativeRead K) :=
  ⟨relativeName K, Simplicial.Map.ext fun x => Subtype.ext (Prod.ext
    (congrArg (fun map => map.apply x.val.1) (boundaryRead_name K))
    (Simplicial.Map.ext fun _ => (show (_ : PUnit) = _ from Subsingleton.elim _ _))), boundaryName_read K⟩

/-- Joint endpoint evaluation is a genuine Kan fibration, using the
    original boundary-by-horn box and the exact two-vertex chart. -/
def endpointKan (kan : SignatureSimplicialHorn.Kan (Simplicial.point K)) :
    SignatureSimplicialHorn.Kan (endpointPair K) := by
  let previous := relativeTest 1 (Simplicial.point K)
  let marked := relativeFibrant 1 (Simplicial.point K) basicProducts
    (SignatureSimplicialFibrantTests.pointMarked (⟨K, ⟨kan⟩⟩ : KanComplex))
  have isoKan : SignatureSimplicialHorn.Kan (relativeRead K) := fun horn square =>
    let inv := relativeInverse K
    ⟨square.bottom.thenMap inv.inv,
      (congrArg (·.thenMap inv.inv) square.commutes).symm.trans (congrArg square.top.thenMap inv.forward_inv),
      congrArg square.bottom.thenMap inv.inv_forward⟩
  exact composeKan previous (relativeRead K) (Classical.choice marked.1) isoKan

/-- The actual constant-path insertion into the literal path object. -/
def constantPath : Simplicial.Map K (paths K) :=
  curry (snd interval K)

theorem constantPath_ends :
    (constantPath K).thenMap (endpointPair K) = diagonal K :=
  Simplicial.Map.ext fun x => Prod.ext (K.ident x) (K.ident x)

private def meet {n : Nat} (left right : OrdinalMap n 1) : OrdinalMap n 1 :=
  ⟨fun i => min (left.value i) (right.value i),
    fun {i j} order => by
      have lhs := left.mono order
      have rhs := right.mono order
      change min (left.value i).val (right.value i).val ≤ min (left.value j).val (right.value j).val
      change (left.value i).val ≤ (left.value j).val at lhs
      change (right.value i).val ≤ (right.value j).val at rhs
      omega⟩

private theorem meetZero {n : Nat} (clock : OrdinalMap n 1) :
    meet clock (constantTime n false) = constantTime n false :=
  SignatureSimplicialOrdinals.ext fun _ => Fin.ext (Nat.min_zero _)

private theorem meetOne {n : Nat} (clock : OrdinalMap n 1) :
    meet clock (constantTime n true) = clock :=
  SignatureSimplicialOrdinals.ext fun i => Fin.ext
    (Nat.min_eq_left (Nat.le_of_lt_succ (clock.value i).isLt))

private def turning {n : Nat} (line : (paths K).grade n) (time : OrdinalMap n 1) : (paths K).grade n where
  apply point := line.apply (⟨meet point.1.down (point.2.down.comp time)⟩, point.2)
  natural a point := line.natural a (⟨meet point.1.down (point.2.down.comp time)⟩, point.2)

/-- Contract all paths to constant paths at their original lower
    endpoint, using the actual meet of the two ordinal clocks. -/
def constantPathHomotopy :
    Simplicial.Homotopy ((endpoint K false).thenMap (constantPath K)) (Simplicial.Map.identity (paths K)) where
  value := turning K
  zero {n} line := by
    apply Simplicial.Map.ext
    intro m point
    have read := (line.natural point.2.down (⟨constantTime n false⟩, ⟨OrdinalMap.identity n⟩)).symm
    change line.apply (⟨meet point.1.down (constantTime m false)⟩, point.2) = _
    rw [meetZero]
    exact read.symm
  one line := Simplicial.Map.ext fun point => congrArg (fun time => line.apply (⟨time⟩, point.2)) (meetOne _)
  natural _ _ _ := Simplicial.Map.ext fun _ => rfl

/-- Constant paths are inverted by actual realized one-endpoint
    retraction and its all-degree homotopy. -/
def constantPathInverse : Inverse (nativeRealization.functor.map (constantPath K)) := by
  let r := nativeRealization.functor
  have first : (constantPath K).thenMap (endpoint K false) = Simplicial.Map.identity K :=
    Simplicial.Map.ext K.ident
  exact ⟨r.map (endpoint K false),
    (r.map_comp (constantPath K) (endpoint K false)).symm.trans ((congrArg r.map first).trans (r.map_id _)),
    (r.map_comp (endpoint K false) (constantPath K)).symm.trans
      ((nativeRealization.homotopy (constantPathHomotopy K)).trans (r.map_id _))⟩

/-- The literal path space between two fixed points of K. -/
abbrev pathSpace (points : Simplicial.Map Simplicial.Point (product K K)) :=
  SignatureSimplicialDependentSections.pullback (endpointPair K) points

def pathSpaceKan (kan : SignatureSimplicialHorn.Kan (Simplicial.point K))
    (points : Simplicial.Map Simplicial.Point (product K K)) :
    SignatureSimplicialHorn.Kan (Simplicial.point (pathSpace K points)) :=
  SignatureSimplicialDependentSections.baseChangeKan (endpointPair K) points (endpointKan K kan)

end
end NatCubical.Glue.Sections.SignatureSimplicialLiteralPaths
