import CubicalSignatureNativeUniverseArityReindex

namespace NatCubical.Glue.Sections.SignatureNativeUniverseArityCartesian

open SignatureIdentityCompiler (Context)
open SignatureNativeMixedPrefixes (Prefix)
open SignatureNativePrefixExpressions (Shape Morphism)
open SignatureNativePrefixUniverseModels (Model Arrow)
open SignatureNativeUniverseArityReindex (model map displayRead includeLift map_reads)

universe u

noncomputable section

variable {B : Context.{u}} {P : Prefix B} {D S : Shape P.paths} (arity : Morphism D S)
  {X Y : Model S} (arrow : Arrow X Y) (original : arrow.value.Lift)

private theorem fits_before {d : Nat} (parameter : (D.space X.old).At d)
    (value : (model arity Y).total.At d)
    (fits : (model arity Y).projection.apply value = (D.change arrow.old).apply parameter) :
    Y.projection.apply ((displayRead arity Y).value.apply value) =
      (S.change arrow.old).apply ((arity.map X.old).apply parameter) :=
  (congrArg (arity.map Y.old).apply fits).trans
    (congrArg (fun m => m.apply parameter) (arity.natural arrow.old)).symm

private abbrev namedLift {d : Nat} (parameter : (D.space X.old).At d)
    (value : (model arity Y).total.At d)
    (fits : (model arity Y).projection.apply value = (D.change arrow.old).apply parameter) :=
  original.lift ((arity.map X.old).apply parameter) ((displayRead arity Y).value.apply value)
    (fits_before arity arrow parameter value fits)

private theorem named_base {d : Nat} (parameter : (D.space X.old).At d)
    (value : (model arity Y).total.At d)
    (fits : (model arity Y).projection.apply value = (D.change arrow.old).apply parameter) :
    X.projection.apply (namedLift arity arrow original parameter value fits) = (arity.map X.old).apply parameter :=
  original.lift_parameter _ _ (fits_before arity arrow parameter value fits)

private abbrev pulledLift {d : Nat} (parameter : (D.space X.old).At d)
    (value : (model arity Y).total.At d)
    (fits : (model arity Y).projection.apply value = (D.change arrow.old).apply parameter) :=
  (includeLift arity X).lift parameter (namedLift arity arrow original parameter value fits)
    (named_base arity arrow original parameter value fits)

/-- A Cartesian whole-family comparison stays Cartesian after the
    actual change of arity. Lift the old whole value, then name it
    over the new earlier argument. -/
def mapLift : ((map arity arrow).value).Lift where
  lift := pulledLift arity arrow original
  lift_parameter parameter value fits :=
    (includeLift arity X).lift_parameter _ _ (named_base arity arrow original parameter value fits)
  lift_value parameter value fits := by
    let chosen := pulledLift arity arrow original parameter value fits
    apply (includeLift arity Y).ext
    · exact ((map arity arrow).value.over chosen).trans
        ((congrArg (D.change arrow.old).apply
          ((includeLift arity X).lift_parameter _ _ (named_base arity arrow original parameter value fits))).trans fits.symm)
    · exact (congrArg (fun m => m.apply chosen) (map_reads arity arrow)).trans
        ((congrArg arrow.value.value.apply
          ((includeLift arity X).lift_value _ _ (named_base arity arrow original parameter value fits))).trans
          (original.lift_value _ _ (fits_before arity arrow parameter value fits)))
  ext := by
    intro d first last sameBase sameValue
    apply (includeLift arity X).ext sameBase
    apply original.ext
    · exact congrArg (arity.map X.old).apply sameBase
    · have front := congrArg (fun m => m.apply first) (map_reads arity arrow)
      have back := congrArg (fun m => m.apply last) (map_reads arity arrow)
      exact front.symm.trans ((congrArg (displayRead arity Y).value.apply sameValue).trans back)

section Reflection

variable (surjective : ∀ {d} (point : (S.space X.old).At d),
  ∃ name : (D.space X.old).At d, (arity.map X.old).apply name = point)
  (pulled : ((map arity arrow).value).Lift)

private abbrev name {d : Nat} (point : (S.space X.old).At d) :=
  Classical.choose (surjective point)

private theorem name_exact {d : Nat} (point : (S.space X.old).At d) :
    (arity.map X.old).apply (name arity surjective point) = point :=
  Classical.choose_spec (surjective point)

private theorem fits_after {d : Nat} (point : (S.space X.old).At d) (value : Y.total.At d)
    (fits : Y.projection.apply value = (S.change arrow.old).apply point) :
    Y.projection.apply value =
      (arity.map Y.old).apply ((D.change arrow.old).apply (name arity surjective point)) :=
  fits.trans ((congrArg (S.change arrow.old).apply (name_exact arity surjective point).symm).trans
    (congrArg (fun m => m.apply (name arity surjective point)) (arity.natural arrow.old)))

private abbrev targetName {d : Nat} (point : (S.space X.old).At d) (value : Y.total.At d)
    (fits : Y.projection.apply value = (S.change arrow.old).apply point) :=
  (includeLift arity Y).lift ((D.change arrow.old).apply (name arity surjective point)) value
    (fits_after arity arrow surjective point value fits)

private theorem target_named {d : Nat} (point : (S.space X.old).At d) (value : Y.total.At d)
    (fits : Y.projection.apply value = (S.change arrow.old).apply point) :
    (model arity Y).projection.apply (targetName arity arrow surjective point value fits) =
      (D.change arrow.old).apply (name arity surjective point) :=
  (includeLift arity Y).lift_parameter _ _ (fits_after arity arrow surjective point value fits)

private abbrev result {d : Nat} (point : (S.space X.old).At d) (value : Y.total.At d)
    (fits : Y.projection.apply value = (S.change arrow.old).apply point) :=
  pulled.lift (name arity surjective point) (targetName arity arrow surjective point value fits)
    (target_named arity arrow surjective point value fits)

/-- A Cartesian comparison is reflected by any degreewise-surjective
    change of source arity. A name of the argument suffices, since
    uniqueness identifies the original result for all choices. -/
def reflectLift : arrow.value.Lift where
  lift point value fits := (displayRead arity X).value.apply (result arity arrow surjective pulled point value fits)
  lift_parameter point value fits :=
    (congrArg (arity.map X.old).apply (pulled.lift_parameter _ _
      (target_named arity arrow surjective point value fits))).trans (name_exact arity surjective point)
  lift_value point value fits :=
    let chosen := result arity arrow surjective pulled point value fits
    (congrArg (fun m => m.apply chosen) (map_reads arity arrow)).symm.trans
      ((congrArg (displayRead arity Y).value.apply (pulled.lift_value _ _
        (target_named arity arrow surjective point value fits))).trans
        ((includeLift arity Y).lift_value _ _ (fits_after arity arrow surjective point value fits)))
  ext := by
    intro d first last sameBase sameValue
    let localBase := name arity surjective (X.projection.apply first)
    let beforeFit := (name_exact arity surjective (X.projection.apply first)).symm
    let afterFit := sameBase.symm.trans beforeFit
    let before := (includeLift arity X).lift localBase first beforeFit
    let after := (includeLift arity X).lift localBase last afterFit
    have firstBase := (includeLift arity X).lift_parameter localBase first beforeFit
    have lastBase := (includeLift arity X).lift_parameter localBase last afterFit
    have firstRead := (includeLift arity X).lift_value localBase first beforeFit
    have lastRead := (includeLift arity X).lift_value localBase last afterFit
    have matching : (map arity arrow).value.value.apply before = (map arity arrow).value.value.apply after := by
      apply (includeLift arity Y).ext
      · exact ((map arity arrow).value.over before).trans
          ((congrArg (D.change arrow.old).apply (firstBase.trans lastBase.symm)).trans
            ((map arity arrow).value.over after).symm)
      · exact (congrArg (fun m => m.apply before) (map_reads arity arrow)).trans
          ((congrArg arrow.value.value.apply firstRead).trans
          (sameValue.trans
          ((congrArg arrow.value.value.apply lastRead).symm.trans
            (congrArg (fun m => m.apply after) (map_reads arity arrow)).symm)))
    have named := pulled.ext (firstBase.trans lastBase.symm) matching
    exact firstRead.symm.trans ((congrArg (displayRead arity X).value.apply named).trans lastRead)

include surjective in
theorem cartesian_iff : Nonempty (((map arity arrow).value).Lift) ↔ Nonempty arrow.value.Lift :=
  ⟨fun ⟨lifted⟩ => ⟨reflectLift arity arrow surjective lifted⟩,
    fun ⟨lifted⟩ => ⟨mapLift arity arrow lifted⟩⟩

end Reflection

end
end NatCubical.Glue.Sections.SignatureNativeUniverseArityCartesian
