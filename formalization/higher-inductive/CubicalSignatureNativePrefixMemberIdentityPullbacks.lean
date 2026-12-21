import CubicalSignatureNativePrefixMemberIdentitySemantics
import CubicalSignatureNativePrefixShapePullbacks
import CubicalSignatureNativePrefixCodeLineMatchingGlue

namespace NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentityPullbacks

open SignatureIdentityCompiler (Context)
open SignatureNativePrefixPaths (Paths)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixArityLimits (pathShape product)
open SignatureNativePrefixShapePullbacks (AtPullback path_pullback product_pullback compatibility_pullback)
open SignatureNativePrefixRelativeIdentityRequests (Requests)
open SignatureNativePrefixMemberIdentitySemantics (presentation interpreted evaluatedIdentity evaluated evaluatedProjection evaluatedTotal
  members members_at SelectedMember meaning meaning_endpoint)
open SignatureNativePrefixDisplayPresentation (Presentation)
open SignatureNativePrefixEndpointTotals (Motions)
open SignatureNativePrefixCodeLineMatchingGlue (EndpointSupport)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativeGuardedCellModelsPullbacks (TotalPullback)
open PrincipalMatching (SortCategory)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open RoofLocalization (Functor)
open OperationalHypercovers (Pullback)

universe u x y

noncomputable section

variable {B : Context.{u}} {C : SortCategory.{x,y}}
  {carrier : Functor C (SignatureNativeDependentSorts.category B)} {P : Paths carrier}
  {X Y Z : C.Obj} {a : C.Hom X Z} {b : C.Hom Y Z}

section Transport

variable {A D : Shape P} (to : Morphism A D) (restore : Morphism D A)
  (to_from : to.thenMap restore = Morphism.id A)
  (cone : Pullback a b) (native : AtPullback D cone)

private abbrev Original := (A.change b).pullback (A.change a)

private theorem commute {H K : C.Obj} (f : C.Hom H K) {d : Nat} (point : (A.space H).At d) :
    (D.change f).apply ((to.map H).apply point) = (to.map K).apply ((A.change f).apply point) :=
  congrArg (fun move => move.apply point) (to.natural f)

private theorem uncommute {H K : C.Obj} (f : C.Hom H K) {d : Nat} (point : (D.space H).At d) :
    (A.change f).apply ((restore.map H).apply point) = (restore.map K).apply ((D.change f).apply point) :=
  congrArg (fun move => move.apply point) (restore.natural f)

include to_from in
private theorem undo (H : C.Obj) {d : Nat} (point : (A.space H).At d) :
    (restore.map H).apply ((to.map H).apply point) = point :=
  congrArg (fun move : Morphism A A => (move.map H).apply point) to_from

private def into : Map (Original (A := A) (a := a) (b := b)) ((D.change b).pullback (D.change a)) where
  apply point := ⟨((to.map X).apply point.val.1, (to.map Y).apply point.val.2),
    (commute to b point.val.2).trans
      ((congrArg (to.map Z).apply point.property).trans (commute to a point.val.1).symm)⟩
  natural point sub := Subtype.ext (Prod.ext ((to.map X).natural point.val.1 sub) ((to.map Y).natural point.val.2 sub))

include to_from in
/-- Transport the actual presheaf pullback along a split embedding of
    evaluated shapes, keeping both original chosen cone arrows. -/
def transport : AtPullback A cone where
  square := Map.equal_of_apply_eq fun point => by
    let mapped := (to.map cone.apex).apply point
    have joined := (congrArg (D.change a).apply (commute to cone.left point)).symm.trans
      ((congrArg (fun move => move.apply mapped) native.square).trans
        (congrArg (D.change b).apply (commute to cone.right point)))
    have read := (commute to a ((A.change cone.left).apply point)).symm.trans
      (joined.trans (commute to b ((A.change cone.right).apply point)))
    exact (undo to restore to_from Z _).symm.trans
      ((congrArg (restore.map Z).apply read).trans (undo to restore to_from Z _))
  unpack := ((into to).thenMap native.unpack).thenMap (restore.map cone.apex)
  unpack_left := Map.equal_of_apply_eq fun point =>
    (uncommute restore cone.left (native.unpack.apply ((into to).apply point))).trans
      ((congrArg (restore.map X).apply (congrArg (fun move => move.apply ((into to).apply point)) native.unpack_left)).trans
        (undo to restore to_from X _))
  unpack_right := Map.equal_of_apply_eq fun point =>
    (uncommute restore cone.right (native.unpack.apply ((into to).apply point))).trans
      ((congrArg (restore.map Y).apply (congrArg (fun move => move.apply ((into to).apply point)) native.unpack_right)).trans
        (undo to restore to_from Y _))
  unpack_pair point := by
    let mapped := (to.map cone.apex).apply point
    have coordinates {d : Nat} {value : (A.space cone.apex).At d}
        (pair : (Original (A := A) (a := a) (b := b)).At d)
        (left : pair.val.1 = (A.change cone.left).apply value)
        (right : pair.val.2 = (A.change cone.right).apply value) :
        (into to).apply pair = (⟨((D.change cone.left).apply ((to.map cone.apex).apply value),
          (D.change cone.right).apply ((to.map cone.apex).apply value)),
          (congrArg (fun move => move.apply ((to.map cone.apex).apply value)) native.square).symm⟩ :
          ((D.change b).pullback (D.change a)).At d) := by
      apply Subtype.ext
      exact Prod.ext
        ((congrArg (to.map X).apply left).trans (commute to cone.left value).symm)
        ((congrArg (to.map Y).apply right).trans (commute to cone.right value).symm)
    exact (congrArg (fun pair => (restore.map cone.apex).apply (native.unpack.apply pair))
      (coordinates _ rfl rfl)).trans
      ((congrArg (restore.map cone.apex).apply (native.unpack_pair mapped)).trans
        (undo to restore to_from cone.apex point))

end Transport

section Relative

variable {S E I : Shape P} {over : Morphism E I} (display : Presentation over)
  (index : Morphism S I) (ends : Bool → Morphism S E) (typed : ∀ side, (ends side).thenMap over = index)
  (cone : Pullback a b)

private abbrev R := SignatureNativePrefixMemberIdentitySemantics.relative over index ends typed

private abbrev represented := presentation display index ends typed

/-- Each coordinate of the prescribed path request is transported by the
    corresponding actual pullback. The whole line is kept as one coordinate. -/
def relativePullback (s : AtPullback S cone) (e : AtPullback E cone) (i : AtPullback I cone) :
    AtPullback (R index ends typed) cone := by
  let productE := product_pullback (part := fun _ : ULift.{u} Bool => E) cone (fun _ => e)
  let productI := product_pullback (part := fun _ : ULift.{u} Bool => I) cone (fun _ => i)
  let requests := compatibility_pullback cone (SignatureNativePrefixRelativeIdentityRequests.projectEnds over)
    (SignatureNativePrefixRelativeIdentityRequests.baseEnds I) productE (path_pullback cone i) productI
  exact compatibility_pullback cone (SignatureNativePrefixRelativeIdentityRequests.prescribed over index ends typed)
    (SignatureNativePrefixRelativeIdentityRequests.observe over) s (path_pullback cone e) requests

/-- The interpreted compact member-identity family preserves the same
    chosen cone on all generalized elements under the displayed shape hypotheses. -/
def endpointPullback (s : AtPullback S cone) (e : AtPullback E cone) (i : AtPullback I cone) :
    TotalPullback ((interpreted display index ends typed).change a).value
      ((interpreted display index ends typed).change b).value
      ((interpreted display index ends typed).change cone.left).value
      ((interpreted display index ends typed).change cone.right).value :=
  transport (represented display index ends typed).unpack (represented display index ends typed).pack
    (represented display index ends typed).unpack_pack
    cone (relativePullback index ends typed cone s e i)

end Relative

section Lexical

open SignatureKaposiKovacsSyntax (Host Scope RawTerm)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativePrefixInfinitaryCodeSemantics (Meaning)

variable {prior : Prefix B} {scope : Scope.{u}} {host : Host.{u}} {site : Site prior.paths scope}
  {written first last : RawTerm} (code : Meaning host site written) (motion : Motions code.endpoint)
  (a : SelectedMember code motion first) (b : SelectedMember code motion last)

def lexicalEndpointSupport (base : prior.Supported site.input) (operand : EndpointSupport prior code.endpoint) :
    EndpointSupport prior (evaluatedIdentity code motion a b) :=
  fun x y fib => endpointPullback (evaluated code motion) (Morphism.id site.input) (members code motion a b)
    (members_at code motion a b) (prior.pullback x y fib).1.cone (base x y fib) (operand x y fib) (base x y fib)

/-- The pulled-back cone supports the literal output of lexical formation. -/
def lexicalMeaningEndpointSupport (base : prior.Supported site.input) (operand : EndpointSupport prior code.endpoint) :
    EndpointSupport prior (meaning code motion a b).endpoint :=
  (meaning_endpoint code motion a b).symm ▸ lexicalEndpointSupport code motion a b base operand

end Lexical
end
end NatCubical.Glue.Sections.SignatureNativePrefixMemberIdentityPullbacks
