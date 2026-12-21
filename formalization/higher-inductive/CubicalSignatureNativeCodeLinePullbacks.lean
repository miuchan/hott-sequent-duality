import CubicalSignatureNativeUniverseRoofs
import CubicalSignatureKaposiKovacsDisplayedExternal
import CubicalSignatureAlgebraMapCubes
import CubicalRussellLines

namespace NatCubical.Glue.Sections.SignatureNativeCodeLinePullbacks

open BoundSides (CubeSub)
open ConstructorIdentityIntegration (NamedLine)
open SignatureIdentityCompiler (Context)
open SignatureNativeUniverseRoofs (Model Arrow Marked chosenPullback pullbackUniform)
open SignatureAlgebraMapCubes (Parameters)
open SignatureKaposiKovacsDisplayedExternal (liftMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownDenominators
  (UniformFillers)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.RoofLocalization (Inverse)

universe u

noncomputable section

section Reindex

variable {B P : Context.{u}} (change : Map P B) {X Y Z : Model B}
  (arrow : Arrow X Y)

private abbrev chart (X : Model B) := X.family.reindexFamilyMap change

private theorem movesOver {d : Nat} (point : (X.reindex change).family.total.At d) :
    Y.family.projection.apply (arrow.value.apply ((chart change X).value.apply point)) =
      change.apply ((X.reindex change).family.projection.apply point) :=
  (arrow.over ((chart change X).value.apply point)).trans ((chart change X).over point)

/-- Restrict an arbitrary native fibre map to the specified base substitution. -/
def reindexArrow : Arrow (X.reindex change) (Y.reindex change) :=
  ⟨liftMap (Y.family.reindexLift change) (X.reindex change).family.projection
    ((chart change X).value.thenMap arrow.value) (movesOver change arrow),
    fun point => (Y.family.reindexLift change).lift_parameter _ _ (movesOver change arrow point)⟩

theorem reindexArrow_apply_project {d : Nat} (point : (X.reindex change).family.total.At d) :
    (chart change Y).value.apply ((reindexArrow change arrow).value.apply point) =
      arrow.value.apply ((chart change X).value.apply point) :=
  (Y.family.reindexLift change).lift_value _ _ (movesOver change arrow point)

theorem reindexArrow_project :
    (reindexArrow change arrow).thenFamily (chart change Y) = (chart change X).thenFamily arrow :=
  FamilyMap.equal_of_value_eq (reindexArrow_apply_project change arrow)

theorem reindexArrow_then (next : Arrow Y Z) :
    reindexArrow change (arrow.thenFamily next) = (reindexArrow change arrow).thenFamily (reindexArrow change next) := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  apply (Z.family.reindexLift change).ext
  · exact ((reindexArrow change (arrow.thenFamily next)).over point).trans
      (((reindexArrow change arrow).thenFamily (reindexArrow change next)).over point).symm
  · calc
      _ = next.value.apply (arrow.value.apply ((chart change X).value.apply point)) :=
        reindexArrow_apply_project change (arrow.thenFamily next) point
      _ = next.value.apply ((chart change Y).value.apply ((reindexArrow change arrow).value.apply point)) :=
        congrArg next.value.apply (reindexArrow_apply_project change arrow point).symm
      _ = _ := (reindexArrow_apply_project change next ((reindexArrow change arrow).value.apply point)).symm

abbrev literalBaseChange := arrow.value.pullback (chart change Y).value

private def pack : Map (X.reindex change).family.total (literalBaseChange change arrow) where
  apply point := ⟨((reindexArrow change arrow).value.apply point, (chart change X).value.apply point),
    (reindexArrow_apply_project change arrow point).symm⟩
  natural point sub := Subtype.ext (Prod.ext ((reindexArrow change arrow).value.natural point sub)
    ((chart change X).value.natural point sub))

private theorem backOver {d : Nat} (point : (literalBaseChange change arrow).At d) :
    X.family.projection.apply point.val.2 = change.apply point.val.1.1 :=
  (arrow.over point.val.2).symm.trans ((congrArg Y.family.projection.apply point.property).trans
    ((chart change Y).over point.val.1))

private def unpack : Map (literalBaseChange change arrow) (X.reindex change).family.total :=
  liftMap (X.family.reindexLift change)
    ((arrow.value.pullbackProjection (chart change Y).value).thenMap (Y.reindex change).family.projection)
    (arrow.value.pullbackForget (chart change Y).value) (backOver change arrow)

private theorem unpack_over {d : Nat} (point : (literalBaseChange change arrow).At d) :
    (X.reindex change).family.projection.apply ((unpack change arrow).apply point) = point.val.1.1 :=
  (X.family.reindexLift change).lift_parameter _ _ (backOver change arrow point)

private theorem unpack_reads {d : Nat} (point : (literalBaseChange change arrow).At d) :
    (chart change X).value.apply ((unpack change arrow).apply point) = point.val.2 :=
  (X.family.reindexLift change).lift_value _ _ (backOver change arrow point)

private theorem unpack_arrow {d : Nat} (point : (literalBaseChange change arrow).At d) :
    (reindexArrow change arrow).value.apply ((unpack change arrow).apply point) = point.val.1 := by
  apply (Y.family.reindexLift change).ext
  · exact ((reindexArrow change arrow).over ((unpack change arrow).apply point)).trans (unpack_over change arrow point)
  · exact (reindexArrow_apply_project change arrow ((unpack change arrow).apply point)).trans
      ((congrArg arrow.value.apply (unpack_reads change arrow point)).trans point.property)

private theorem unpack_pack {d : Nat} (point : (X.reindex change).family.total.At d) :
    (unpack change arrow).apply ((pack change arrow).apply point) = point := by
  apply (X.family.reindexLift change).ext
  · exact (unpack_over change arrow ((pack change arrow).apply point)).trans ((reindexArrow change arrow).over point)
  · exact unpack_reads change arrow ((pack change arrow).apply point)

/-- Restriction of the actual marked map is a base change of its total-space lifting problem. -/
def reindexUniform (uniform : UniformFillers (over := arrow.value) Cofibrations.original) :
    UniformFillers (over := (reindexArrow change arrow).value) Cofibrations.original :=
  UniformFillers.retract (larger := arrow.value.pullbackProjection (chart change Y).value) {
    intoDomain := pack change arrow
    backDomain := unpack change arrow
    intoBase := Map.identityMap _
    backBase := Map.identityMap _
    intoSquare _ := rfl
    backSquare := unpack_arrow change arrow
    domainCancel := unpack_pack change arrow
    baseCancel _ := rfl } (uniform.pullback (chart change Y).value)

theorem reindexMarked (marked : Marked arrow) : Marked (reindexArrow change arrow) :=
  marked.elim fun uniform => ⟨reindexUniform change arrow uniform⟩

end Reindex

section Comparison

variable {B P : Context.{u}} (change : Map P B) {X Y Z : Model B} (a : Arrow X Z) (b : Arrow Y Z)
  (uniform : UniformFillers (over := b.value) Cofibrations.original)

abbrev originalPullback := chosenPullback a b uniform

abbrev changedPullback := chosenPullback (reindexArrow change a) (reindexArrow change b) (reindexUniform change b uniform)

private abbrev originalApex := (originalPullback a b uniform).apex.reindex change
private abbrev changedApex := (changedPullback change a b uniform).apex

private def forwardPoint {d : Nat} (point : (originalApex change a b uniform).family.total.At d) :
    (changedApex change a b uniform).family.total.At d := by
  let left : (X.reindex change).family.total.At d := ⟨point.1, point.2.left⟩
  let right : (Y.reindex change).family.total.At d := ⟨point.1, point.2.right⟩
  refine ⟨point.1, ⟨point.2.left, point.2.right, ?_⟩⟩
  apply (Z.family.reindexLift change).ext
  · exact ((reindexArrow change b).over right).trans ((reindexArrow change a).over left).symm
  · exact (reindexArrow_apply_project change b right).trans
      (point.2.agrees.trans (reindexArrow_apply_project change a left).symm)

private def backwardPoint {d : Nat} (point : (changedApex change a b uniform).family.total.At d) :
    (originalApex change a b uniform).family.total.At d := by
  let left : (X.reindex change).family.total.At d := ⟨point.1, point.2.left⟩
  let right : (Y.reindex change).family.total.At d := ⟨point.1, point.2.right⟩
  refine ⟨point.1, ⟨point.2.left, point.2.right, ?_⟩⟩
  exact (reindexArrow_apply_project change b right).symm.trans
    ((congrArg (chart change Z).value.apply point.2.agrees).trans (reindexArrow_apply_project change a left))

private theorem forward_left_at {d : Nat} (point : (originalApex change a b uniform).family.total.At d) :
    (changedPullback change a b uniform).left.value.apply (forwardPoint change a b uniform point) =
      (reindexArrow change (originalPullback a b uniform).left).value.apply point :=
  rfl

private theorem forward_right_at {d : Nat} (point : (originalApex change a b uniform).family.total.At d) :
    (changedPullback change a b uniform).right.value.apply (forwardPoint change a b uniform point) =
      (reindexArrow change (originalPullback a b uniform).right).value.apply point :=
  rfl

private theorem local_ext {d : Nat} {first next : (changedApex change a b uniform).family.total.At d}
    (left : (changedPullback change a b uniform).left.value.apply first = (changedPullback change a b uniform).left.value.apply next)
    (right : (changedPullback change a b uniform).right.value.apply first = (changedPullback change a b uniform).right.value.apply next) :
    first = next := by
  let f := reindexArrow change a
  let g := reindexArrow change b
  exact (SignatureNativeUniverseRoofs.unpack_pack f g first).symm.trans
    ((congrArg (SignatureNativeUniverseRoofs.unpack f g).apply (Subtype.ext (Prod.ext left right))).trans
      (SignatureNativeUniverseRoofs.unpack_pack f g next))

/-- The reindexed original pullback and the pullback of the reindexed
    arrows have the same two actual fibre entries. -/
def forward : Arrow (originalApex change a b uniform) (changedApex change a b uniform) where
  value := {
    apply := forwardPoint change a b uniform
    natural point sub := by
      apply local_ext change a b uniform
      · let left := (changedPullback change a b uniform).left.value
        let old := (reindexArrow change (originalPullback a b uniform).left).value
        exact (left.natural _ sub).symm.trans
          ((congrArg (fun value => (X.reindex change).family.total.restrict value sub) (forward_left_at change a b uniform point)).trans
            ((old.natural point sub).trans (forward_left_at change a b uniform _).symm))
      · let right := (changedPullback change a b uniform).right.value
        let old := (reindexArrow change (originalPullback a b uniform).right).value
        exact (right.natural _ sub).symm.trans
          ((congrArg (fun value => (Y.reindex change).family.total.restrict value sub) (forward_right_at change a b uniform point)).trans
            ((old.natural point sub).trans (forward_right_at change a b uniform _).symm)) }
  over _ := rfl

def backward : Arrow (changedApex change a b uniform) (originalApex change a b uniform) where
  value := {
    apply := backwardPoint change a b uniform
    natural point sub := by
      have same := (forward change a b uniform).value.natural (backwardPoint change a b uniform point) sub
      exact congrArg (backwardPoint change a b uniform) same.symm }
  over _ := rfl

theorem forward_left : (forward change a b uniform).thenFamily (changedPullback change a b uniform).left =
    reindexArrow change (originalPullback a b uniform).left :=
  FamilyMap.equal_of_value_eq (forward_left_at change a b uniform)

theorem forward_right : (forward change a b uniform).thenFamily (changedPullback change a b uniform).right =
    reindexArrow change (originalPullback a b uniform).right :=
  FamilyMap.equal_of_value_eq (forward_right_at change a b uniform)

theorem forward_backward : (forward change a b uniform).thenFamily (backward change a b uniform) =
    FamilyMap.identityFamily (originalApex change a b uniform).family.projection :=
  FamilyMap.equal_of_value_eq fun _ => rfl

theorem backward_forward : (backward change a b uniform).thenFamily (forward change a b uniform) =
    FamilyMap.identityFamily (changedApex change a b uniform).family.projection :=
  FamilyMap.equal_of_value_eq fun _ => rfl

def comparePullback : Inverse (E := SignatureNativeUniverseRoofs.category P) (forward change a b uniform) :=
  ⟨backward change a b uniform, forward_backward change a b uniform, backward_forward change a b uniform⟩

theorem original_left_marked : Marked (reindexArrow change (originalPullback a b uniform).left) :=
  ⟨reindexUniform change (originalPullback a b uniform).left (pullbackUniform a b uniform)⟩

theorem changed_left_marked : Marked (changedPullback change a b uniform).left :=
  ⟨pullbackUniform (reindexArrow change a) (reindexArrow change b) (reindexUniform change b uniform)⟩

end Comparison

section NamedCodeLines

variable {B C : Context.{u}}

abbrev Cylinder (B : Context.{u}) : Context.{u} := Parameters B 1

def endpointMap (B : Context.{u}) (side : Bool) : Map B (Cylinder B) where
  apply point := (point, RelativeMapHomotopy.endPosition side)
  natural _ _ := Prod.ext rfl (by cases side <;> rfl)

/-- A named line is an actual map on the cylinder, evaluated at the
    full supplied clock including substitutions mixing both blocks. -/
def nameLine (line : NamedLine B C) : Map (Cylinder B) C where
  apply point := Quot.lift (fun name : CubeSub 1 _ => C.restrict (line.value point.1) (substituteNewest (name 0)))
    (fun _ _ same => C.congruent _ (substituteNewest_equiv (same 0))) point.2
  natural point sub := by
    rcases point with ⟨parameter, name⟩
    induction name using Quot.ind with
    | mk move =>
      change C.restrict (C.restrict (line.value parameter) (substituteNewest (move 0))) sub =
        C.restrict (line.value (B.restrict parameter sub)) (substituteNewest ((move 0).subst sub))
      rw [C.compose, substituteNewest_restrict, ← C.compose, line.natural]

theorem nameLine_endpoint (line : NamedLine B C) (side : Bool) :
    (endpointMap B side).thenMap (nameLine line) = line.endpoint side := by
  apply Map.equal_of_apply_eq
  intro d point
  cases side
  · exact line.end_at point false
  · exact line.end_at point true

private abbrev freeClock (d : Nat) : (representable 1).At (d+1) :=
  Quot.mk _ (fun _ => .literal 0 true)

def readLine (named : Map (Cylinder B) C) : NamedLine B C where
  value {d} point := named.apply (B.restrict point CubeSub.weaken, freeClock d)
  natural point sub := (named.natural _ sub.lift).trans
    (congrArg named.apply (Prod.ext (restrict_weaken_lift B point sub) rfl))
  endpoint side := (endpointMap B side).thenMap named
  end_at point side := (named.natural _ (CubeSub.close side)).trans
    (congrArg named.apply (Prod.ext (restrict_weaken_close B point side) (by cases side <;> rfl)))

theorem name_readLine (named : Map (Cylinder B) C) : nameLine (readLine named) = named := by
  apply Map.equal_of_apply_eq
  rintro d ⟨parameter, name⟩
  induction name using Quot.ind with
  | mk move =>
    refine (named.natural (B.restrict parameter CubeSub.weaken, freeClock d) (substituteNewest (move 0))).trans ?_
    apply congrArg named.apply
    apply Prod.ext
    · exact (B.compose parameter CubeSub.weaken (substituteNewest (move 0))).trans
        ((congrArg (B.restrict parameter) (funext fun _ => rfl)).trans (B.identity parameter))
    · apply congrArg (Quot.mk _)
      funext coordinate
      have only : coordinate = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ coordinate.isLt))
      cases only
      rfl

variable (line : NamedLine B russellUniverse.{u})

abbrev lineCode := nameLine line

abbrev lineFamily : Model (Cylinder B) := Russell.decodeFibrant (lineCode line)

theorem lineFamily_endpoint (side : Bool) :
    (lineFamily line).reindex (endpointMap B side) = Russell.decodeFibrant (line.endpoint side) :=
  ((⟨Russell.decoded, Russell.decodedKan⟩ : Fibrant.{u+1,u} russellUniverse.{u}).reindex_compose (lineCode line) (endpointMap B side)).trans
    (congrArg Russell.decodeFibrant (nameLine_endpoint line side))

variable {line} {middle target : NamedLine B russellUniverse.{u}}
  (first : Arrow (lineFamily line) (lineFamily target)) (next : Arrow (lineFamily middle) (lineFamily target))
  (uniform : UniformFillers (over := next.value) Cofibrations.original)

/-- The apex of the whole-cylinder pullback is named by an actual code line. -/
def pullbackLine : NamedLine B russellUniverse.{u} := readLine (originalPullback first next uniform).apex.classify

theorem pullbackLine_family : lineFamily (pullbackLine first next uniform) = (originalPullback first next uniform).apex :=
  (congrArg Russell.decodeFibrant (name_readLine _)).trans (Russell.decodeFibrant_classify _)

abbrev endpointPullback (side : Bool) := changedPullback (endpointMap B side) first next uniform

/-- Restriction to either signed endpoint gives the chosen marked pullback
    of the two restricted native arrows, up to a strict fibre-map isomorphism. -/
def compareEndpointPullback (side : Bool) := comparePullback (endpointMap B side) first next uniform

end NamedCodeLines

end
end NatCubical.Glue.Sections.SignatureNativeCodeLinePullbacks
