import CubicalSignatureNativeCheckedTorusJComposition

namespace NatCubical.Glue.Sections.SignatureNativeTorusJTriplePasting

open SignatureIdentityCompiler (Context)
open SignatureNativeTorusJComposition (Site Arrow read request selected compare compare_end sameRequest successive sameEnds)
open SignatureNativeTorusProtectedFillers (hornUniform postFiller postHorn post_horn)
open SignatureNativeTorusCheckedFillers (data ambient)
open SignatureNativeRelativeSectionCubes (evaluate evaluate_end pathMap parallel parallel_end)
open SignatureNativePointedEndpointFilling (relativeEndsUniform)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration
  (relativeEndsMap)
open BoundSides (CubeSub)

universe u

noncomputable section

variable {S : Context.{u}} {A B C D : Site S} (f : Arrow A B) (g : Arrow B C) (h : Arrow C D)

private abbrev move {start finish : Site S} (arrow : Arrow start finish) :=
  postFiller (data start.reader).over arrow.value

private def rebase {Q V : Context.{u}} {over : Map V Q} {first next : Map S Q}
    (same : first = next) (line : RelativeMapHomotopy first over) : RelativeMapHomotopy next over := same ▸ line

private theorem rebase_end {Q V : Context.{u}} {over : Map V Q} {first next : Map S Q}
    (same : first = next) (line : RelativeMapHomotopy first over) (side : Bool) :
    ((rebase same line).atEnd side).value = (line.atEnd side).value := by
  cases same
  rfl

private theorem request_change (order : Bool) :
    (request B order).thenMap (postHorn (data B.reader).over g.value) = request C order :=
  (congrArg (selected B order).thenMap (post_horn (data B.reader).over g.value).symm).trans (sameRequest g order)

private def push (order : Bool) : RelativeMapHomotopy (request C order) (read C) :=
  rebase (request_change g order) (evaluate (request B order) (compare f order) (move g)
    (postHorn (data B.reader).over g.value) (post_horn (data B.reader).over g.value))

private theorem push_end (order side : Bool) :
    ((push f g order).atEnd side).value =
      if side then (selected B order).thenMap (move g) else (selected A order).thenMap (move (f.thenDo g)) := by
  unfold push
  rw [rebase_end, evaluate_end, compare_end]
  cases side <;> rfl

private abbrev kan := hornUniform (data D.reader).over (ambient D.reader)

private abbrev first (order : Bool) := push f (g.thenDo h) order
private abbrev middle (order : Bool) := push g h order
private abbrev last (order : Bool) := compare h order

private theorem joins_first (order : Bool) : (first f g h order).atEnd true = (middle g h order).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d probe
  exact congrArg (fun map => map.apply probe) ((push_end f (g.thenDo h) order true).trans (push_end g h order false).symm)

private theorem joins_next (order : Bool) : (middle g h order).atEnd true = (last h order).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d probe
  exact congrArg (fun map => map.apply probe) ((push_end g h order true).trans (compare_end h order false).symm)

/-- Successively transport all three selected J comparisons to the
    final protected horn before pasting their whole paths. -/
def successiveTriple (order : Bool) : RelativeMapHomotopy (request D order) (read D) :=
  RelativeMapHomotopy.rightAssociated (kan (D := D)).kan (first f g h order) (middle g h order)
    (joins_first f g h order) (last h order) (joins_next g h order)

/-- The actual Kan associator between both successive parenthesizations
    fixes the final horn and the two outside fillers. -/
abbrev successiveAssociator (order : Bool) := RelativeMapHomotopy.associator (kan (D := D)).kan
  (first f g h order) (middle g h order) (joins_first f g h order) (last h order) (joins_next g h order)

abbrev successiveAssociator_end (order side : Bool) := RelativeMapHomotopy.associator_end (kan (D := D)).kan
  (first f g h order) (middle g h order) (joins_first f g h order) (last h order) (joins_next g h order) side

abbrev successiveAssociator_fixed (order side : Bool) {d : Nat} (probe : S.At d) :=
  RelativeMapHomotopy.associator_fixed (kan (D := D)).kan (first f g h order) (middle g h order)
    (joins_first f g h order) (last h order) (joins_next g h order) side probe

private abbrev direct (order : Bool) := compare ((f.thenDo g).thenDo h) order

private theorem direct_triple_end (order side : Bool) :
    ((direct f g h order).atEnd side).value = ((successiveTriple f g h order).atEnd side).value := by
  cases side
  · rw [successiveTriple, RelativeMapHomotopy.rightAssociated, RelativeMapHomotopy.concatenate_left, push_end, compare_end]
    rfl
  · rw [successiveTriple, RelativeMapHomotopy.rightAssociated, RelativeMapHomotopy.concatenate_right,
      RelativeMapHomotopy.concatenate_right, compare_end]
    exact (compare_end h order true).symm

private abbrev changeOrder (right order : Bool) : RelativeMapHomotopy (request D order) (read D) :=
  if right then successive f (g.thenDo h) order else successive (f.thenDo g) h order

private theorem grouped_end (right order side : Bool) :
    ((direct f g h order).atEnd side).value = ((changeOrder f g h right order).atEnd side).value := by
  cases right
  · exact sameEnds (f.thenDo g) h order side
  · exact sameEnds f (g.thenDo h) order side

private abbrev overPaths := relativeEndsMap (read D)
private abbrev fixed (order : Bool) := (pathMap (request D order) (direct f g h order)).thenMap (overPaths (D := D))

private def binary (right order : Bool) : RelativeMapHomotopy (fixed f g h order) (overPaths (D := D)) :=
  if right then SignatureNativeTorusJComposition.composition f (g.thenDo h) order
  else SignatureNativeTorusJComposition.composition (f.thenDo g) h order

private theorem binary_end (right order side : Bool) :
    ((binary f g h right order).atEnd side).value =
      if side then pathMap (request D order) (changeOrder f g h right order)
      else pathMap (request D order) (direct f g h order) := by
  cases right
  · exact SignatureNativeTorusJComposition.composition_end (f.thenDo g) h order side
  · exact SignatureNativeTorusJComposition.composition_end f (g.thenDo h) order side

private theorem fixed_grouped (right order : Bool) :
    (pathMap (request D order) (changeOrder f g h right order)).thenMap (overPaths (D := D)) = fixed f g h order := by
  apply Map.equal_of_apply_eq
  intro d probe
  apply PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration.RelativeEnds.ext
  · exact (((changeOrder f g h right order).lineAt probe).trans ((direct f g h order).lineAt probe).symm)
  · exact funext fun side => congrArg (fun map => map.apply probe) (grouped_end f g h right order side).symm

private theorem fixed_successive (order : Bool) :
    (pathMap (request D order) (successiveTriple f g h order)).thenMap (overPaths (D := D)) = fixed f g h order := by
  apply Map.equal_of_apply_eq
  intro d probe
  apply PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPathFibration.RelativeEnds.ext
  · exact (((successiveTriple f g h order).lineAt probe).trans ((direct f g h order).lineAt probe).symm)
  · exact funext fun side => congrArg (fun map => map.apply probe) (direct_triple_end f g h order side).symm

private abbrev uniform := relativeEndsUniform (read D) (kan (D := D))

private def finish (right order : Bool) : RelativeMapHomotopy (fixed f g h order) (overPaths (D := D)) :=
  SignatureNativeRelativeSectionCubes.join (uniform (D := D)) (fixed f g h order)
    (pathMap (request D order) (changeOrder f g h right order)) (pathMap (request D order) (successiveTriple f g h order))
    (fixed_grouped f g h right order) (fixed_successive f g h order)

private theorem finish_end (right order side : Bool) :
    ((finish f g h right order).atEnd side).value =
      if side then pathMap (request D order) (successiveTriple f g h order)
      else pathMap (request D order) (changeOrder f g h right order) :=
  SignatureNativeRelativeSectionCubes.join_end (uniform (D := D)) (fixed f g h order)
    (pathMap (request D order) (changeOrder f g h right order)) (pathMap (request D order) (successiveTriple f g h order))
    (fixed_grouped f g h right order) (fixed_successive f g h order) side

private theorem glue (right order : Bool) :
    (binary f g h right order).atEnd true = (finish f g h right order).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d probe
  exact congrArg (fun map => map.apply probe) ((binary_end f g h right order true).trans (finish_end f g h right order false).symm)

/-- First compare the two grouped arrows, then complete the resulting
    comparison against the same canonical successive triple. -/
def pasting (right order : Bool) : RelativeMapHomotopy (fixed f g h order) (overPaths (D := D)) :=
  RelativeMapHomotopy.concatenate (uniform (D := D)).kan (binary f g h right order) (finish f g h right order) (glue f g h right order)

theorem pasting_end (right order side : Bool) :
    ((pasting f g h right order).atEnd side).value =
      if side then pathMap (request D order) (successiveTriple f g h order)
      else pathMap (request D order) (direct f g h order) := by
  cases side
  · rw [pasting, RelativeMapHomotopy.concatenate_left]
    exact binary_end f g h right order false
  · rw [pasting, RelativeMapHomotopy.concatenate_right]
    exact finish_end f g h right order true

private theorem pastings_same_ends (order side : Bool) :
    ((pasting f g h false order).atEnd side).value = ((pasting f g h true order).atEnd side).value :=
  (pasting_end f g h false order side).trans (pasting_end f g h true order side).symm

/-- The two completed grouped pastings of three checked J arrows have
    a higher comparison fixing their direct and successive endpoints. -/
def tripleCoherence (order : Bool) := parallel (uniform (D := D)) (fixed f g h order)
  (pasting f g h false order) (pasting f g h true order) (pastings_same_ends f g h order)

abbrev tripleCoherence_end (order side : Bool) := parallel_end (uniform (D := D)) (fixed f g h order)
  (pasting f g h false order) (pasting f g h true order) (pastings_same_ends f g h order) side

abbrev tripleCoherence_restrict (order : Bool) {d e : Nat} (probe : S.At d) (sub : CubeSub d e) :=
  (tripleCoherence f g h order).natural probe sub

section Native

open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixLexicalSites (Site)
open SignatureNativeCheckedTorusPrefix (installed)
open SignatureNativeTorusCompositeSource (Reflexive)
open SignatureNativeCheckedTorusFifthCoherentTransport (nativeMove)
open SignatureNativeCheckedTorusJComposition (nativeArity nativeArrowAt)

attribute [local irreducible] SignatureNativeCheckedTorusFifthModels.checkedReader

variable {K : Context.{u}} {P : Prefix K} {initial : Scope.{u}} (site : Site P.paths initial)
  (host : Host.{u}) (accepts : Reflexive host)
  {W X Y Z : (installed site host accepts).models.Obj}
  (first : (installed site host accepts).models.Hom W X)
  (next : (installed site host accepts).models.Hom X Y)
  (last : (installed site host accepts).models.Hom Y Z)
  (exterior : Map S (nativeArity site host accepts W))

private abbrev firstNative := nativeArrowAt site host accepts first exterior

private abbrev nextExterior := exterior.thenMap (nativeMove site host accepts first).base

private abbrev nextNative := nativeArrowAt site host accepts next (nextExterior site host accepts first exterior)

private abbrev lastNative := nativeArrowAt site host accepts last
  ((nextExterior site host accepts first exterior).thenMap (nativeMove site host accepts next).base)

/-- The two completed grouped binary pastings for three actual strict
    model arrows over the same arbitrary exterior arity. -/
abbrev nativeTripleCoherence (order : Bool) := tripleCoherence
  (firstNative site host accepts first exterior) (nextNative site host accepts first next exterior)
  (lastNative site host accepts first next last exterior) order

abbrev nativeTripleCoherence_end (order side : Bool) := tripleCoherence_end
  (firstNative site host accepts first exterior) (nextNative site host accepts first next exterior)
  (lastNative site host accepts first next last exterior) order side

abbrev nativeTripleCoherence_restrict (order : Bool) {d e : Nat} (probe : S.At d) (sub : CubeSub d e) :=
  (nativeTripleCoherence site host accepts first next last exterior order).natural probe sub

abbrev nativeSuccessiveAssociator_end (order side : Bool) := successiveAssociator_end
  (firstNative site host accepts first exterior) (nextNative site host accepts first next exterior)
  (lastNative site host accepts first next last exterior) order side

end Native

end
end NatCubical.Glue.Sections.SignatureNativeTorusJTriplePasting
