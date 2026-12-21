import CubicalSignatureNativeCompiledPairedVerticalMaps
import CubicalSignatureNativeVerticalAttachmentBaseChange
import CubicalSignatureNativeSliceAlgebraBaseChange

namespace NatCubical.Glue.Sections.SignatureNativePairedVerticalBaseChange

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixRecursiveCellTower (Object Move)
open SignatureNativeCompiledPairedVerticalTower (row rawInput rawGuard rawFirstGuard rawBoundary)
open SignatureNativeCompiledPairedVerticalMaps (rawTheory)
open SignatureNativeVerticalBaseChange (pull pullMove clockIso)
open SignatureNativePrefixVerticalPathTower (ClockBoundary)
open SignatureNativePathInputRule (Clock)
open SignatureNativeSliceAlgebraBaseChange (SignatureChange)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.CubicalMaps (Iso)

universe u

noncomputable section

variable {A N : Context.{u}} (base : Map N A) (X : Object A)

private abbrev rowIso := clockIso base Clock X

private def inputForward : Map ((rawInput N).obj (pull base X)).total (pull base ((rawInput A).obj X)).total where
  apply point :=
    let first := (rowIso base X).forward.apply point.val.1
    let next := (rowIso base X).forward.apply point.val.2
    ⟨(first.val.1, ⟨(first.val.2, next.val.2), congrArg base.apply point.property⟩), rfl⟩
  natural {_ e} point sub := by
    let first := (rowIso base X).forward.natural point.val.1 sub
    let next := (rowIso base X).forward.natural point.val.2 sub
    exact Subtype.ext (Prod.ext (congrArg (fun value : (pull base ((row A).obj X)).total.At e => value.val.1) first)
      (Subtype.ext (Prod.ext
        (congrArg (fun value : (pull base ((row A).obj X)).total.At e => value.val.2) first)
        (congrArg (fun value : (pull base ((row A).obj X)).total.At e => value.val.2) next))))

private def inputBackward : Map (pull base ((rawInput A).obj X)).total ((rawInput N).obj (pull base X)).total where
  apply point :=
    let first := (rowIso base X).backward.apply ⟨(point.val.1, point.val.2.val.1), point.property⟩
    let next := (rowIso base X).backward.apply ⟨(point.val.1, point.val.2.val.2), point.val.2.property.trans point.property⟩
    ⟨(first, next), rfl⟩
  natural point sub := Subtype.ext (Prod.ext
    ((rowIso base X).backward.natural ⟨(point.val.1, point.val.2.val.1), point.property⟩ sub)
    ((rowIso base X).backward.natural ⟨(point.val.1, point.val.2.val.2), point.val.2.property.trans point.property⟩ sub))

/-- The whole paired arity after result-base change retains the two
    original lines, both clocks, and their single common new index. -/
def inputIso : Iso ((rawInput N).obj (pull base X)).total (pull base ((rawInput A).obj X)).total where
  forward := inputForward base X
  backward := inputBackward base X
  backward_forward {d} point := by
    let named := (inputForward base X).apply point
    let restored : (pull base ((row A).obj X)).total.At d :=
      ⟨(named.val.1, named.val.2.val.2), named.val.2.property.trans named.property⟩
    have same : restored = (rowIso base X).forward.apply point.val.2 :=
      Subtype.ext (Prod.ext point.property.symm rfl)
    exact Subtype.ext (Prod.ext ((rowIso base X).backward_forward point.val.1)
      ((congrArg (rowIso base X).backward.apply same).trans ((rowIso base X).backward_forward point.val.2)))
  forward_backward {d} point := by
    let first := (rowIso base X).forward_backward ⟨(point.val.1, point.val.2.val.1), point.property⟩
    let next := (rowIso base X).forward_backward ⟨(point.val.1, point.val.2.val.2), point.val.2.property.trans point.property⟩
    exact Subtype.ext (Prod.ext (congrArg (fun value : (pull base ((row A).obj X)).total.At d => value.val.1) first)
      (Subtype.ext (Prod.ext
        (congrArg (fun value : (pull base ((row A).obj X)).total.At d => value.val.2) first)
        (congrArg (fun value : (pull base ((row A).obj X)).total.At d => value.val.2) next))))

def inputMove : Move ((rawInput N).obj (pull base X)) (pull base ((rawInput A).obj X)) :=
  ⟨(inputIso base X).forward, rfl⟩

def inputBack : Move (pull base ((rawInput A).obj X)) ((rawInput N).obj (pull base X)) :=
  ⟨(inputIso base X).backward, rfl⟩

theorem input_back_natural {Y : Object A} (f : Move X Y) :
    (pullMove base ((rawInput A).map f)).thenDo (inputBack base Y) =
      (inputBack base X).thenDo ((rawInput N).map (pullMove base f)) := rfl

private def guardForward : Map ((rawGuard N).obj (pull base X)).total (pull base ((rawGuard A).obj X)).total where
  apply point :=
    let received := (inputIso base X).forward.apply point.val
    ⟨(received.val.1, ⟨received.val.2, point.property⟩), received.property⟩
  natural {_ e} point sub := by
    let received := (inputIso base X).forward.natural point.val sub
    exact Subtype.ext (Prod.ext (congrArg (fun point : (pull base ((rawInput A).obj X)).total.At e => point.val.1) received)
      (Subtype.ext (congrArg (fun point : (pull base ((rawInput A).obj X)).total.At e => point.val.2) received)))

private def guardBackward : Map (pull base ((rawGuard A).obj X)).total ((rawGuard N).obj (pull base X)).total where
  apply point := ⟨(inputIso base X).backward.apply ⟨(point.val.1, point.val.2.val), point.property⟩, point.val.2.property⟩
  natural point sub := Subtype.ext
    ((inputIso base X).backward.natural ⟨(point.val.1, point.val.2.val), point.property⟩ sub)

/-- The first clock has the same signed guard in the pulled arity. -/
def guardIso : Iso ((rawGuard N).obj (pull base X)).total (pull base ((rawGuard A).obj X)).total where
  forward := guardForward base X
  backward := guardBackward base X
  backward_forward point := Subtype.ext ((inputIso base X).backward_forward point.val)
  forward_backward {d} point := by
    let received := (inputIso base X).forward_backward ⟨(point.val.1, point.val.2.val), point.property⟩
    exact Subtype.ext (Prod.ext (congrArg (fun point : (pull base ((rawInput A).obj X)).total.At d => point.val.1) received)
      (Subtype.ext (congrArg (fun point : (pull base ((rawInput A).obj X)).total.At d => point.val.2) received)))

def guardMove : Move ((rawGuard N).obj (pull base X)) (pull base ((rawGuard A).obj X)) :=
  ⟨(guardIso base X).forward, rfl⟩

def guardBack : Move (pull base ((rawGuard A).obj X)) ((rawGuard N).obj (pull base X)) :=
  ⟨(guardIso base X).backward, rfl⟩

theorem guard_back :
    (pullMove base ((rawTheory A).includeGuard X)).thenDo (inputBack base X) =
      (guardBack base X).thenDo ((rawTheory N).includeGuard (pull base X)) := rfl

/-- The guarded first vertical endpoint is the original boundary at
    either sign, including arbitrary restrictions of the second path. -/
theorem boundary_back :
    (guardBack base X).thenDo (rawBoundary N (pull base X)) = pullMove base (rawBoundary A X) := by
  apply Subtype.ext
  apply Map.equal_of_apply_eq
  intro d point
  let first := (pullMove base (rawFirstGuard A X)).val.apply point
  have reads := congrArg (fun map => map.val.apply ((clockIso base ClockBoundary X).backward.apply first))
    (SignatureNativeVerticalBaseChange.boundary_square base X)
  exact reads.trans (congrArg (pullMove base (SignatureNativePrefixVerticalPathTower.boundary X)).val.apply
    ((clockIso base ClockBoundary X).forward_backward first))

theorem clock_reads {d : Nat} (point : ((rawInput N).obj (pull base X)).total.At d) :
    ((inputIso base X).forward.apply point).val.2.val.1.2 = point.val.1.2 ∧
      ((inputIso base X).forward.apply point).val.2.val.2.2 = point.val.2.2 := ⟨rfl, rfl⟩

/-- The original paired arity and first-guard boundary satisfy the
    exact hypotheses of the lifted slice adjunction. -/
def signatureChange : SignatureChange base (rawTheory A) (rawTheory N) where
  input := {
    forward := inputMove base
    backward := inputBack base
    into_out X := Subtype.ext (Map.equal_of_apply_eq (inputIso base X).backward_forward)
    out_into X := Subtype.ext (Map.equal_of_apply_eq (inputIso base X).forward_backward)
    backwards {X _Y} f := input_back_natural base X f }
  guard := {
    forward := guardMove base
    backward := guardBack base
    into_out X := Subtype.ext (Map.equal_of_apply_eq (guardIso base X).backward_forward)
    out_into X := Subtype.ext (Map.equal_of_apply_eq (guardIso base X).forward_backward)
    backwards _ := rfl }
  inclusion := guard_back base
  boundary := boundary_back base

end
end NatCubical.Glue.Sections.SignatureNativePairedVerticalBaseChange
