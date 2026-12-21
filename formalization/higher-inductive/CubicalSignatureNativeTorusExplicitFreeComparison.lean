import CubicalSignatureNativeTorusExplicitHornComparison

namespace NatCubical.Glue.Sections.SignatureNativeTorusExplicitFreeComparison

open BoundSides (CubeSub)
open SquareAxes (swapFresh)
open SignatureIdentityCompiler (Context)
open SignatureNativePathInputRule (Clock)
open SignatureNativePointedChoiceFilling (Cube restrict)
open SignatureNativeTorusCheckedFillers (data filler)
open SignatureNativeTorusActualMotive (emitted_value)
open SignatureNativeTorusSquareDecode (readLoop)
open SignatureNativeTorusProtectedFillers (post_name)
open SignatureNativeTorusSquareCubeChart (nameBlock readBlock nameBlock_readBlock readBlock_nameBlock
  nameBlock_restrict liftExterior_succ liftExterior_zero)
open SignatureNativeTorusJComposition (Site Filled Arrow upper upper_named)
open SignatureNativeTorusExplicitHornComparison (bridge bridge_end explicit uniform explicit_free explicit_end
  standard standard_checked)
open PrincipalMatching.DecodedConstructors.ProfileCompiler.Independent.PrefixLimits.CoverModels
open BrownMappingPaths (paths)
open BrownMappingPathFibration (relativeEndsMap)

universe u

noncomputable section

private theorem clockRead_natural {E : Context.{u}} {d e : Nat} (cube : Cube Clock.{u} E d) (sub : CubeSub d e) :
    E.restrict (readBlock E (n := 1) (d := d) cube) sub.lift =
      readBlock E (n := 1) (d := e) (restrict cube sub) := by
  let value := readBlock E (n := 1) (d := d) cube
  have recorded := nameBlock_readBlock E (n := 1) (d := d) cube
  have moved := nameBlock_restrict E (n := 1) (d := d) value sub
  rw [liftExterior_succ, liftExterior_zero] at moved
  exact (readBlock_nameBlock E (n := 1) (d := e) (E.restrict value sub.lift)).symm.trans
    (congrArg (readBlock E (n := 1) (d := e)) (moved.symm.trans (congrArg (fun cube => restrict cube sub) recorded)))

variable {S : Context.{u}}

/-- The free face of the complete horn filler is itself a natural
    whole path in the original ambient native display. -/
def upperMap (site : Site S) : Map (Filled site) (paths (data site.reader).total) where
  apply point := upper site point
  natural point sub :=
    (clockRead_natural (restrict point (CubeSub.close true)) sub).trans
      (congrArg (readBlock (data site.reader).total (n := 1))
        (Box.end_restrict (context := SignatureNativeTorusProtectedFillers.Maps (E := (data site.reader).total))
          point sub true))

variable {first last : Site S} (f : Arrow first last)

/-- Read the free face of the earlier explicit-to-uniform composite
    witness, retaining both higher comparison directions. -/
def freeBridge {d : Nat} (order : Bool) (point : S.At d) :
    (data last.reader).total.At (((d+1)+1)+1) :=
  (upperMap last).apply ((bridge f order).line point)

theorem freeBridge_natural {d e : Nat} (order : Bool) (point : S.At d) (sub : CubeSub d e) :
    (data last.reader).total.restrict (freeBridge f order point) sub.lift.lift.lift =
      freeBridge f order (S.restrict point sub) :=
  ((upperMap last).natural ((bridge f order).line point) sub.lift.lift).trans
    (congrArg (upperMap last).apply ((bridge f order).natural point sub))

/-- The first comparison face is exactly the earlier explicit
    two-wall comparison, including its whole free square. -/
theorem freeBridge_choice_original {d : Nat} (order : Bool) (point : S.At d) :
    (data last.reader).total.restrict
      ((data last.reader).total.restrict (freeBridge f order point) (CubeSub.close false).lift.lift) (swapFresh d) =
      (SignatureNativeTorusJTransport.compare first.reader last.reader first.parameter last.parameter
        f.value f.reads first.converts last.converts first.checked last.checked order point).value := by
  have atSide : ((bridge f order).atEnd false).value.apply point = (explicit f order).line point := by
    simpa only [Bool.false_eq_true, ite_false] using congrArg (fun name => name.apply point) (bridge_end f order false)
  have signed := ((upperMap last).natural ((bridge f order).line point) (CubeSub.close false).lift).trans
    (congrArg (upperMap last).apply atSide)
  exact (congrArg (fun value => (data last.reader).total.restrict value (swapFresh d)) signed).trans
    (explicit_free f order point)

/-- The opposite comparison face is the whole free face of the
    uniform comparison in the same protected horn. -/
theorem freeBridge_choice_uniform {d : Nat} (order : Bool) (point : S.At d) :
    (data last.reader).total.restrict (freeBridge f order point) (CubeSub.close true).lift.lift =
      upper last ((uniform f order).line point) := by
  have atSide : ((bridge f order).atEnd true).value.apply point = (uniform f order).line point := by
    simpa only [ite_true] using congrArg (fun name => name.apply point) (bridge_end f order true)
  exact ((upperMap last).natural ((bridge f order).line point) (CubeSub.close true).lift).trans
    (congrArg (upperMap last).apply atSide)

private theorem heldEndpoint {d : Nat} (order side : Bool) (point : S.At d) :
    (Filled last).restrict ((bridge f order).line point) (CubeSub.close side) =
      (Filled last).restrict (((explicit f order).atEnd side).value.apply point) CubeSub.weaken := by
  have lies := (bridge f order).lineAt point
  exact congrArg (fun cube => cube.point side) lies

/-- The earlier two compared endpoint fillers remain fixed in the
    higher comparison. Their free faces are stationary along its time. -/
theorem freeBridge_fixed {d : Nat} (order side : Bool) (point : S.At d) :
    (data last.reader).total.restrict (freeBridge f order point) (CubeSub.close side).lift =
      (data last.reader).total.restrict
        (upper last (((explicit f order).atEnd side).value.apply point)) CubeSub.weaken.lift := by
  let ending := ((explicit f order).atEnd side).value.apply point
  change (paths (data last.reader).total).restrict ((upperMap last).apply ((bridge f order).line point)) (CubeSub.close side) =
    (paths (data last.reader).total).restrict ((upperMap last).apply ending) (CubeSub.weaken : CubeSub d (d+1))
  exact ((upperMap last).natural ((bridge f order).line point) (CubeSub.close side)).trans
    ((congrArg (upperMap last).apply (heldEndpoint f order side point)).trans
      ((upperMap last).natural ending CubeSub.weaken).symm)


theorem explicit_checked_end {d : Nat} (order side : Bool) (point : S.At d) :
    upper last (((explicit f order).atEnd side).value.apply point) =
      if side then readLoop last.reader (last.checked order).output (last.parameter.apply point)
      else f.value.value.apply (readLoop first.reader (first.checked order).output (first.parameter.apply point)) := by
  cases side with
  | false =>
    have named := congrArg (fun map => upper last (map.apply point)) (explicit_end f order false)
    exact named.trans ((congrArg (upper last) (post_name (data first.reader).over f.value _)).trans
      ((upper_named last _).trans ((f.value.value.natural _ (CubeSub.close true)).trans
        (congrArg f.value.value.apply (emitted_value first.reader order first.converts (first.checked order).call
          (first.checked order).output (first.checked order).returned (first.parameter.apply point)).symm))))
  | true =>
    have named := congrArg (fun map => upper last (map.apply point)) (explicit_end f order true)
    exact named.trans (standard_checked last order point)

/-- The fixed sides of the released comparison are the written
    J outputs themselves, weakened only in the new comparison time. -/
theorem freeBridge_fixed_emitted {d : Nat} (order side : Bool) (point : S.At d) :
    (data last.reader).total.restrict (freeBridge f order point) (CubeSub.close side).lift =
      (data last.reader).total.restrict
        (if side then readLoop last.reader (last.checked order).output (last.parameter.apply point)
          else f.value.value.apply (readLoop first.reader (first.checked order).output (first.parameter.apply point)))
        CubeSub.weaken.lift :=
  (freeBridge_fixed f order side point).trans
    (congrArg (fun value => (data last.reader).total.restrict value CubeSub.weaken.lift)
      (explicit_checked_end f order side point))

end
end NatCubical.Glue.Sections.SignatureNativeTorusExplicitFreeComparison
