import CubicalSignatureNativeTorusProtectedFillers

namespace NatCubical.Glue.Sections.SignatureNativeTorusJComposition

open BoundSides (CubeSub)
open SignatureIdentityCompiler (Context)
open SignatureKaposiKovacsSyntax (Host Scope)
open SignatureNativeTorusCompositeSource (PrefixRead Reflexive)
open SignatureNativeTorusCheckedFillers (data ambient filler filler_natural)
open SignatureNativeTorusActualMotive (CheckedComposition emitted_value)
open SignatureNativeTorusSquareDecode (readLoop)
open SignatureNativeTorusJTransport (OriginalReads transported)
open SignatureNativeTorusProtectedFillers (Horn Maps readHorn nameFill nameFill_restrict nameFill_cap same_horn
  hornUniform postFiller postHorn post_horn post_name)
open SignatureNativeTorusSquareCubeChart (readBlock readBlock_nameBlock)
open SignatureNativePointedChoiceFilling (restrict)
open SignatureNativeRelativeSectionCubes (join join_end evaluate evaluate_end parallel parallel_end pathMap)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths (paths)

universe u

noncomputable section

/-- An evaluated site supplies both original checked composition calls. -/
structure Site (S : Context.{u}) where
  host : Host.{u}
  scope : Scope.{u}
  reader : PrefixRead host scope
  parameter : Map S scope.total
  converts : Reflexive host
  checked : ∀ side, CheckedComposition reader converts side

variable {S : Context.{u}}

abbrev Filled (site : Site S) := paths (Maps (E := (data site.reader).total))
abbrev Request (site : Site S) := Horn (data site.reader).over
abbrev read (site : Site S) := readHorn (data site.reader).over

/-- An actual map along the two evaluated sites preserves the
    complete original point and loop coordinates. -/
structure Arrow (first last : Site S) where
  base : Map first.scope.total last.scope.total
  value : FamilyMap (data first.reader).over (data last.reader).over base
  reads : OriginalReads first.reader last.reader first.parameter last.parameter value

variable {first middle last : Site S} (f : Arrow first middle) (g : Arrow middle last)

def Arrow.thenDo : Arrow first last where
  base := f.base.thenMap g.base
  value := f.value.thenFamily g.value
  reads :=
    ⟨(congrArg (fun name => name.thenMap g.base) f.reads.index).trans g.reads.index,
      (congrArg (fun name => name.thenMap g.value.value) f.reads.point).trans g.reads.point,
      fun side => (congrArg (fun name => name.thenMap
        (PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels.BrownMappingPaths.applyPaths
          g.value.value)) (f.reads.loops side)).trans (g.reads.loops side)⟩

def selected (site : Site S) (side : Bool) : Map S (Filled site) where
  apply point := nameFill (filler site.reader side (site.parameter.apply point)).value
  natural point sub := (nameFill_restrict _ sub).trans
    (congrArg nameFill ((filler_natural site.reader side (site.parameter.apply point) sub).trans
      (congrArg (fun cube => (filler site.reader side cube).value) (site.parameter.natural point sub))))

abbrev request (site : Site S) (side : Bool) : Map S (Request site) :=
  (selected site side).thenMap (read site)

private abbrev move (f : Arrow first middle) := postFiller (data first.reader).over f.value
private abbrev moveBase (f : Arrow first middle) := postHorn (data first.reader).over f.value

theorem sameRequest (f : Arrow first middle) (side : Bool) :
    ((selected first side).thenMap (move f)).thenMap (read middle) = request middle side := by
  apply Map.equal_of_apply_eq
  intro d point
  exact (congrArg (read middle).apply (post_name (data first.reader).over f.value
    (filler first.reader side (first.parameter.apply point)).value)).trans
      (same_horn (data middle.reader).over
        (transported first.reader middle.reader first.parameter middle.parameter f.value f.reads side point)
        (filler middle.reader side (middle.parameter.apply point)))

private theorem request_change (f : Arrow first middle) (side : Bool) :
    (request first side).thenMap (moveBase f) = request middle side :=
  (congrArg (selected first side).thenMap (post_horn (data first.reader).over f.value).symm).trans
    (sameRequest f side)

/-- Compare the selected whole source and target fillers in the
    protected fibre of the original three-faced horn. -/
def compare (f : Arrow first middle) (side : Bool) :
    RelativeMapHomotopy (request middle side) (read middle) :=
  join (hornUniform (data middle.reader).over (ambient middle.reader)) (request middle side)
    ((selected first side).thenMap (move f)) (selected middle side) (sameRequest f side) rfl

theorem compare_end (f : Arrow first middle) (order side : Bool) :
    ((compare f order).atEnd side).value =
      if side then selected middle order else (selected first order).thenMap (move f) :=
  join_end (hornUniform (data middle.reader).over (ambient middle.reader)) (request middle order)
    ((selected first order).thenMap (move f)) (selected middle order) (sameRequest f order) rfl side

private def rebase {Q V : Context.{u}} {over : Map V Q} {before after : Map S Q}
    (same : before = after) (line : RelativeMapHomotopy before over) :
    RelativeMapHomotopy after over :=
  same ▸ line

private theorem rebase_end {Q V : Context.{u}} {over : Map V Q} {before after : Map S Q}
    (same : before = after) (line : RelativeMapHomotopy before over) (side : Bool) :
    ((rebase same line).atEnd side).value = (line.atEnd side).value := by
  cases same
  rfl

private def firstLeg (order : Bool) : RelativeMapHomotopy (request last order) (read last) :=
  rebase (request_change g order) (evaluate (request middle order) (compare f order)
    (move g) (moveBase g) (post_horn (data middle.reader).over g.value))

/-- Move the first protected comparison through the second displayed map. -/
abbrev pushedFirst := firstLeg f g

theorem pushedFirst_line (order : Bool) {d : Nat} (point : S.At d) :
    (pushedFirst f g order).line point = (move g).apply ((compare f order).line point) := by
  let line := evaluate (request middle order) (compare f order)
    (move g) (moveBase g) (post_horn (data middle.reader).over g.value)
  have keeps {before after : Map S (Request last)} (same : before = after)
      (prior : RelativeMapHomotopy before (read last)) : (rebase same prior).line point = prior.line point := by
    cases same
    rfl
  exact keeps (request_change g order) line

private theorem firstLeg_end (order side : Bool) :
    ((firstLeg f g order).atEnd side).value = if side then (selected middle order).thenMap (move g)
      else (selected first order).thenMap (move (f.thenDo g)) := by
  unfold firstLeg
  rw [rebase_end, evaluate_end, compare_end]
  cases side <;> rfl

private theorem joinable (order : Bool) :
    (firstLeg f g order).atEnd true = (compare g order).atEnd false := by
  apply FamilyMap.equal_of_value_eq
  intro d point
  exact congrArg (fun name => name.apply point)
    ((firstLeg_end f g order true).trans (compare_end g order false).symm)

theorem pushedFirst_join (order : Bool) : (pushedFirst f g order).atEnd true = (compare g order).atEnd false :=
  joinable f g order

/-- Successively compare the transported whole horn fillers through
    the intermediate checked model. -/
def successive (order : Bool) : RelativeMapHomotopy (request last order) (read last) :=
  RelativeMapHomotopy.concatenate (hornUniform (data last.reader).over (ambient last.reader)).kan
    (firstLeg f g order) (compare g order) (joinable f g order)

theorem sameEnds (order side : Bool) :
    ((compare (f.thenDo g) order).atEnd side).value = ((successive f g order).atEnd side).value := by
  cases side
  · rw [successive, RelativeMapHomotopy.concatenate_left, firstLeg_end, compare_end]
    rfl
  · rw [successive, RelativeMapHomotopy.concatenate_right, compare_end, compare_end]
    rfl

/-- The direct and successive comparisons of the actual selected
    fillers are related by one higher homotopy keeping the entire
    original horn and both whole endpoint fillers fixed. -/
def composition (order : Bool) :=
  parallel (hornUniform (data last.reader).over (ambient last.reader)) (request last order)
    (compare (f.thenDo g) order) (successive f g order) (sameEnds f g order)

theorem composition_end (order side : Bool) :
    ((composition f g order).atEnd side).value =
      if side then pathMap (request last order) (successive f g order)
      else pathMap (request last order) (compare (f.thenDo g) order) :=
  parallel_end (hornUniform (data last.reader).over (ambient last.reader)) (request last order)
    (compare (f.thenDo g) order) (successive f g order) (sameEnds f g order) side

/-- Read the actual composite on the remaining free face of a
    complete named horn filler. -/
def upper {d : Nat} (site : Site S) (filled : (Filled site).At d) : (data site.reader).total.At (d+1) :=
  readBlock (data site.reader).total (n := 1) (d := d) (restrict filled (CubeSub.close true))

theorem upper_named {d : Nat} (site : Site S) (square : (data site.reader).total.At ((d+1)+1)) :
    upper site (nameFill square) = (data site.reader).total.restrict square (CubeSub.close true) :=
  (congrArg (readBlock (data site.reader).total (n := 1) (d := d)) (nameFill_cap square true)).trans
    (readBlock_nameBlock (data site.reader).total _)

theorem checked_end {d : Nat} (f : Arrow first middle) (order side : Bool) (point : S.At d) :
    upper middle (((compare f order).atEnd side).value.apply point) =
      if side then readLoop middle.reader (middle.checked order).output (middle.parameter.apply point)
      else f.value.value.apply (readLoop first.reader (first.checked order).output (first.parameter.apply point)) := by
  have named := congrArg (fun map => upper middle (map.apply point)) (compare_end f order side)
  cases side with
  | false =>
    exact named.trans ((congrArg (upper middle) (post_name (data first.reader).over f.value _)).trans
      ((upper_named middle _).trans ((f.value.value.natural _ (CubeSub.close true)).trans
        (congrArg f.value.value.apply (emitted_value first.reader order first.converts (first.checked order).call
          (first.checked order).output (first.checked order).returned (first.parameter.apply point)).symm))))
  | true =>
    exact named.trans ((upper_named middle _).trans (emitted_value middle.reader order middle.converts (middle.checked order).call
      (middle.checked order).output (middle.checked order).returned (middle.parameter.apply point)).symm)

end
end NatCubical.Glue.Sections.SignatureNativeTorusJComposition
