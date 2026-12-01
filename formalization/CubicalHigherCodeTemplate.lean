import CubicalHigherRecursionEtaCode
import CubicalNormalCodeComparison

namespace NatCubical.HigherRecursion.CodeTemplate

open BoundSides (CubeSub)
open Glue.Sections.NormalCodeComparison (Template View)

def encodeType (d : Nat) : Ty → Template d
  | .nat => .atom 0
  | .arrow domain codomain => .pair (.atom 1) (.pair (encodeType d domain) (encodeType d codomain))
  | .product left right => .pair (.atom 2) (.pair (encodeType d left) (encodeType d right))

def decodeType : View d → Option Ty
  | .atom 0 => some .nat
  | .pair (.atom 1) (.pair domain codomain) => do
    let domain ← decodeType domain
    let codomain ← decodeType codomain
    pure (.arrow domain codomain)
  | .pair (.atom 2) (.pair left right) => do
    let left ← decodeType left
    let right ← decodeType right
    pure (.product left right)
  | _ => none

theorem decodeType_encode (type : Ty) (sub : CubeSub d e) :
    decodeType ((encodeType d type).read sub) = some type := by
  induction type with
  | nat => rfl
  | arrow domain codomain a b =>
    simp only [encodeType, Template.read, decodeType, a, b]
    rfl
  | product left right a b =>
    simp only [encodeType, Template.read, decodeType, a, b]
    rfl

/-- Encode the finite ordinary normal code, including the hidden domain
and product component types needed by the scoped decoder. -/
def encode (d : Nat) : Code → Template d
  | .variable n => .pair (.atom 0) (.atom n)
  | .lambda body => .pair (.atom 1) (encode d body)
  | .application domain function argument =>
    .pair (.atom 2) (.pair (encodeType d domain) (.pair (encode d function) (encode d argument)))
  | .pair left right => .pair (.atom 3) (.pair (encode d left) (encode d right))
  | .first rightType value => .pair (.atom 4) (.pair (encodeType d rightType) (encode d value))
  | .second leftType value => .pair (.atom 5) (.pair (encodeType d leftType) (encode d value))
  | .zero => .atom 6
  | .successor predecessor => .pair (.atom 7) (encode d predecessor)
  | .recursion input atZero method =>
    .pair (.atom 8) (.pair (encode d input) (.pair (encode d atZero) (encode d method)))
  | .annotation => .atom 9

def decode : View d → Option Code
  | .pair (.atom 0) (.atom n) => some (.variable n)
  | .pair (.atom 1) body => (decode body).map Code.lambda
  | .pair (.atom 2) (.pair domain (.pair function argument)) => do
    let domain ← decodeType domain
    let function ← decode function
    let argument ← decode argument
    pure (.application domain function argument)
  | .pair (.atom 3) (.pair left right) => do
    let left ← decode left
    let right ← decode right
    pure (.pair left right)
  | .pair (.atom 4) (.pair rightType value) => do
    let right ← decodeType rightType
    let value ← decode value
    pure (.first right value)
  | .pair (.atom 5) (.pair leftType value) => do
    let left ← decodeType leftType
    let value ← decode value
    pure (.second left value)
  | .atom 6 => some .zero
  | .pair (.atom 7) predecessor => (decode predecessor).map Code.successor
  | .pair (.atom 8) (.pair input (.pair atZero method)) => do
    let input ← decode input
    let atZero ← decode atZero
    let method ← decode method
    pure (.recursion input atZero method)
  | .atom 9 => some .annotation
  | _ => none

theorem decode_encode (code : Code) (sub : CubeSub d e) :
    decode ((encode d code).read sub) = some code := by
  induction code with
  | «variable» n => rfl
  | lambda body ih => simp only [encode, Template.read, decode, ih, Option.map_some]
  | application domain function argument f a =>
    simp only [encode, Template.read, decode, decodeType_encode, f, a]
    rfl
  | pair left right l r =>
    simp only [encode, Template.read, decode, l, r]
    rfl
  | first right value ih =>
    simp only [encode, Template.read, decode, decodeType_encode, ih]
    rfl
  | second left value ih =>
    simp only [encode, Template.read, decode, decodeType_encode, ih]
    rfl
  | zero => rfl
  | successor predecessor ih => simp only [encode, Template.read, decode, ih, Option.map_some]
  | recursion input atZero method a b c =>
    simp only [encode, Template.read, decode, a, b, c]
    rfl
  | annotation => rfl

theorem reads_eq_iff (first next : Code) (sub : CubeSub d e) :
    (encode d first).read sub = (encode d next).read sub ↔ first = next := by
  constructor
  · intro same
    apply Option.some.inj
    simpa only [decode_encode] using congrArg decode same
  · rintro rfl
    rfl

theorem encode_eq_under_reindex (code : Code) (sub : CubeSub d e) :
    (encode d code).reindex sub = encode e code := by
  have typeEq (type : Ty) : (encodeType d type).reindex sub = encodeType e type := by
    induction type <;> simp_all only [encodeType, Template.reindex]
  induction code <;> simp_all only [encode, Template.reindex]

end NatCubical.HigherRecursion.CodeTemplate
