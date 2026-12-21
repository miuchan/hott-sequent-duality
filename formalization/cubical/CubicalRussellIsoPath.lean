import CubicalFibrantIsoEquivalence
import CubicalRussellEquivPath

namespace NatCubical.Glue.Sections

open BoundSides (CubeSub)

universe u

namespace FibrantIso

variable {context : Presheaf.{0}} {source target : Fibrant.{0,u} context}

private theorem cast_heq {A B : Type u} (same : A = B) (member : A) : HEq (cast same member) member := by
  subst B
  rfl

private theorem second_heq {I : Type} {F : I → Type u} {first next : Sigma F}
    (same : first = next) : HEq first.2 next.2 := by
  subst next
  rfl

def onFibre (map : FamilyMap source.family.projection target.family.projection (Map.identityMap context))
    {d : Nat} (parameter : context.At d) (member : source.family.fibre parameter) :
    target.family.fibre parameter :=
  cast (congrArg target.family.fibre (map.over ⟨parameter, member⟩)) (map.value.apply ⟨parameter, member⟩).2

theorem onFibre_total (map : FamilyMap source.family.projection target.family.projection (Map.identityMap context))
    {d : Nat} (parameter : context.At d) (member : source.family.fibre parameter) :
    (⟨parameter, onFibre map parameter member⟩ : target.family.total.At d) = map.value.apply ⟨parameter, member⟩ :=
  Sigma.ext (map.over ⟨parameter, member⟩).symm (cast_heq _ _)

variable (iso : FibrantIso source target)

theorem fibre_forward_backward {d : Nat} (parameter : context.At d) (member : target.family.fibre parameter) :
    onFibre iso.forward parameter (onFibre iso.backward parameter member) = member := by
  have total : (⟨parameter, onFibre iso.forward parameter (onFibre iso.backward parameter member)⟩ :
      target.family.total.At d) = ⟨parameter, member⟩ :=
    (onFibre_total iso.forward parameter _).trans
      ((congrArg iso.forward.value.apply (onFibre_total iso.backward parameter member)).trans
        (iso.forward_backward ⟨parameter, member⟩))
  exact eq_of_heq (second_heq total)

theorem fibre_backward_forward {d : Nat} (parameter : context.At d) (member : source.family.fibre parameter) :
    onFibre iso.backward parameter (onFibre iso.forward parameter member) = member := by
  have total : (⟨parameter, onFibre iso.backward parameter (onFibre iso.forward parameter member)⟩ :
      source.family.total.At d) = ⟨parameter, member⟩ :=
    (onFibre_total iso.backward parameter _).trans
      ((congrArg iso.backward.value.apply (onFibre_total iso.forward parameter member)).trans
        (iso.backward_forward ⟨parameter, member⟩))
  exact eq_of_heq (second_heq total)

end FibrantIso

namespace FamilyMap.Presentation

variable {base : Presheaf.{0}} {raw : Presheaf.{u}} {display : Presheaf.{u}}
variable {rawOver : Map raw base} {displayOver : Map display base}

def identity (over : Map raw base) : FamilyMap.Presentation over over where
  encode := FamilyMap.identityFamily over
  decode := FamilyMap.identityFamily over
  encode_decode _ := rfl
  decode_encode _ := rfl

def exactLift (presentation : FamilyMap.Presentation rawOver displayOver) : presentation.encode.Lift where
  lift _ value _ := presentation.decode.value.apply value
  lift_parameter _ value named := (presentation.decode.over value).trans named
  lift_value _ value _ := presentation.encode_decode value
  ext {_} {left right} _ values :=
    (presentation.decode_encode left).symm.trans
      ((congrArg presentation.decode.value.apply values).trans (presentation.decode_encode right))

theorem kan_exact {cof : Cofibrations} (presentation : FamilyMap.Presentation rawOver displayOver)
    (original : Kan cof rawOver) (candidate : Kan cof displayOver)
    (preserves : presentation.encode.Preserves candidate original) :
    presentation.kan original = candidate :=
  ((presentation.exactLift).liftKan_unique original _ (presentation.encode_preserves original)).trans
    ((presentation.exactLift).liftKan_unique original candidate preserves).symm

end FamilyMap.Presentation

namespace Russell.IsoPath

variable {d : Nat} {A B : RussellCode.{u} d} (iso : FibrantIso A B)

private def zeroTest (d : Nat) : (Extent.newest d false).asFace.Test :=
  (Extent.newest d false).faceTest (fun sub => Extent.newestDecidable false sub)

def zeroAt {e : Nat} (parameter : (representable (d+1)).At e) : Bool :=
  (zeroTest d).exposed parameter

private theorem zeroAt_end {e : Nat} (side : Bool) (parameter : (representable d).At e) :
    zeroAt ((cubeMap (CubeSub.close side)).apply parameter) = !side := by
  induction parameter using Quot.ind with
  | mk sub =>
    cases side
    · exact ((zeroTest d).exposed_iff (Quot.mk _ ((CubeSub.close false).thenDo sub))).mpr
        ((Extent.newest d false).stable (Extent.newest_close_active d false) sub)
    · have actual := (Extent.newest d true).stable (Extent.newest_close_active d true) sub
      cases chosen : zeroAt ((cubeMap (CubeSub.close true)).apply (Quot.mk _ sub))
      · rfl
      · have impossible := ((zeroTest d).exposed_iff (Quot.mk _ ((CubeSub.close true).thenDo sub))).mp chosen
        exact (Extent.newest_disjoint ((CubeSub.close true).thenDo sub) impossible actual).elim

def fibre {e : Nat} (parameter : (representable (d+1)).At e) : Type u :=
  if zeroAt parameter then A.family.fibre ((uaExterior d).apply parameter)
  else B.family.fibre ((uaExterior d).apply parameter)

private theorem fibre_zero {e : Nat} (parameter : (representable (d+1)).At e) (active : zeroAt parameter = true) :
    fibre (A := A) (B := B) parameter = A.family.fibre ((uaExterior d).apply parameter) := by
  unfold fibre
  rw [ite_eq_left active]

private theorem fibre_other {e : Nat} (parameter : (representable (d+1)).At e) (inactive : zeroAt parameter ≠ true) :
    fibre (A := A) (B := B) parameter = B.family.fibre ((uaExterior d).apply parameter) := by
  unfold fibre
  rw [ite_eq_right inactive]

abbrev raw := uaBase B

def encodeAt {e : Nat} (parameter : (representable (d+1)).At e) (member : fibre (A := A) (B := B) parameter) :
    B.family.fibre ((uaExterior d).apply parameter) :=
  if active : zeroAt parameter = true then
    FibrantIso.onFibre iso.forward ((uaExterior d).apply parameter) (cast (fibre_zero parameter active) member)
  else cast (fibre_other parameter active) member

def decodeAt {e : Nat} (parameter : (representable (d+1)).At e) (member : B.family.fibre ((uaExterior d).apply parameter)) :
    fibre (A := A) (B := B) parameter :=
  if active : zeroAt parameter = true then
    cast (fibre_zero parameter active).symm (FibrantIso.onFibre iso.backward ((uaExterior d).apply parameter) member)
  else cast (fibre_other parameter active).symm member

private theorem encode_decode {e : Nat} (parameter : (representable (d+1)).At e)
    (member : B.family.fibre ((uaExterior d).apply parameter)) :
    encodeAt iso parameter (decodeAt iso parameter member) = member := by
  by_cases active : zeroAt parameter = true
  · unfold encodeAt decodeAt
    rw [dite_eq_left active, dite_eq_left active]
    simp [iso.fibre_forward_backward]
  · unfold encodeAt decodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decode_encode {e : Nat} (parameter : (representable (d+1)).At e)
    (member : fibre (A := A) (B := B) parameter) :
    decodeAt iso parameter (encodeAt iso parameter member) = member := by
  by_cases active : zeroAt parameter = true
  · unfold encodeAt decodeAt
    rw [dite_eq_left active, dite_eq_left active]
    simp [iso.fibre_backward_forward]
  · unfold encodeAt decodeAt
    rw [dite_eq_right active, dite_eq_right active]
    simp

private theorem decode_heq {e : Nat} {first next : (representable (d+1)).At e} (names : first = next)
    {left : (raw (B := B)).family.fibre first} {right : (raw (B := B)).family.fibre next}
    (members : HEq left right) : HEq (decodeAt iso first left) (decodeAt iso next right) := by
  subst next
  cases members
  rfl

def displayed : Displayed.{0,u} (representable (d+1)) where
  fibre parameter := fibre (A := A) (B := B) parameter
  restrict {e f parameter} member sub :=
    decodeAt iso ((representable (d+1)).restrict parameter sub)
      ((raw (B := B)).family.restrict (encodeAt iso parameter member) sub)
  identity := by
    intro e parameter member
    exact (decode_heq iso ((representable (d+1)).identity parameter) ((raw (B := B)).family.identity
      (encodeAt iso parameter member))).trans (heq_of_eq (decode_encode iso parameter member))
  compose := by
    intro e f g parameter member first next
    erw [encode_decode]
    exact decode_heq iso ((representable (d+1)).compose parameter first next)
      ((raw (B := B)).family.compose (encodeAt iso parameter member) first next)
  congruent := by
    intro e f parameter member first next same
    exact decode_heq iso ((representable (d+1)).congruent parameter same)
      ((raw (B := B)).family.congruent (encodeAt iso parameter member) same)

def presentation : FamilyMap.Presentation (raw (B := B)).family.projection (displayed iso).projection where
  encode := ⟨{
    apply := fun member => ⟨member.1, encodeAt iso member.1 member.2⟩
    natural := by
      intro e f member sub
      refine Sigma.ext ?_ ?_
      · rfl
      · exact heq_of_eq (encode_decode iso ((representable (d+1)).restrict member.1 sub) _).symm
    }, fun _ => rfl⟩
  decode := ⟨{
    apply := fun member => ⟨member.1, decodeAt iso member.1 member.2⟩
    natural := by
      intro e f member sub
      refine Sigma.ext ?_ ?_
      · rfl
      · change HEq (decodeAt iso _ ((raw (B := B)).family.restrict (encodeAt iso _ (decodeAt iso _ member.2)) sub))
          (decodeAt iso _ ((raw (B := B)).family.restrict member.2 sub))
        erw [encode_decode]
    }, fun _ => rfl⟩
  encode_decode member := Sigma.ext rfl (heq_of_eq (encode_decode iso member.1 member.2))
  decode_encode member := Sigma.ext rfl (heq_of_eq (decode_encode iso member.1 member.2))

def code : RussellCode.{u} (d+1) :=
  ⟨displayed iso, (presentation iso).kan (raw (B := B)).kan⟩

private theorem before_decode {e : Nat} (site : (representable (d+1)).At e) (active : zeroAt site = true)
    (member : fibre (A := A) (B := B) site) :
    encodeAt iso site member = FibrantIso.onFibre iso.forward ((uaExterior d).apply site)
      (cast (fibre_zero (A := A) (B := B) site active) member) := by
  unfold encodeAt
  rw [dite_eq_left active]

private theorem after_decode {e : Nat} (site : (representable (d+1)).At e) (inactive : zeroAt site ≠ true)
    (member : fibre (A := A) (B := B) site) :
    encodeAt iso site member = cast (fibre_other (A := A) (B := B) site inactive) member := by
  unfold encodeAt
  rw [dite_eq_right inactive]

private theorem drop_close (side : Bool) :
    (cubeMap (CubeSub.close side : CubeSub (d+1) d)).thenMap (uaExterior d) = Map.identityMap (representable d) :=
  (cubeMap_compose CubeSub.weaken (CubeSub.close side)).symm.trans
    ((congrArg cubeMap (weaken_close d side)).trans (cubeMap_identity d))

private theorem drop_close_at (side : Bool) {e : Nat} (point : (representable d).At e) :
    (uaExterior d).apply ((cubeMap (CubeSub.close side)).apply point) = point :=
  congrArg (fun map => map.apply point) (drop_close side)

private theorem raw_endpoint (side : Bool) :
    (raw (B := B)).reindex (cubeMap (CubeSub.close side)) = B :=
  (B.reindex_compose (uaExterior d) (cubeMap (CubeSub.close side))).trans
    ((congrArg B.reindex (drop_close side)).trans B.reindex_identity)

private def endpointCompare (side : Bool) :
    FamilyMap B.family.projection (raw (B := B)).family.projection (cubeMap (CubeSub.close side)) :=
  (raw (B := B)).family.realizedMap (cubeMap (CubeSub.close side)) (congrArg Fibrant.family (raw_endpoint (B := B) side))

private theorem endpointCompare_preserves (side : Bool) :
    (endpointCompare (B := B) side).Preserves B.kan (raw (B := B)).kan :=
  (raw (B := B)).realized_preserves _ (raw_endpoint (B := B) side).symm

private def endpointPresentation (side : Bool) :
    FamilyMap.Presentation B.family.projection (if side then B else A).family.projection := by
  cases side
  · exact ⟨iso.forward, iso.backward, iso.backward_forward, iso.forward_backward⟩
  · exact FamilyMap.Presentation.identity B.family.projection

private theorem endpointPresentation_kan (side : Bool) :
    (endpointPresentation iso side).kan B.kan = (if side then B else A).kan := by
  apply FamilyMap.Presentation.kan_exact
  cases side
  · exact iso.forward_preserves
  · exact FamilyMap.identity_preserves B.kan

theorem code_endpoint (side : Bool) :
    russellUniverse.restrict (code iso) (CubeSub.close side) = if side then B else A := by
  let endpoint : RussellCode.{u} d := if side then B else A
  refine (Fibrant.reindex_equal_of_presentations (cubeMap (CubeSub.close side)) (displayed iso) endpoint.family
    (presentation iso) (endpointPresentation iso side) (raw (B := B)).kan B.kan (endpointCompare (B := B) side)
      (endpointCompare_preserves (B := B) side) ?_ ?_).trans ?_
  · intro e parameter
    cases side
    · exact (fibre_zero ((cubeMap (CubeSub.close false)).apply parameter) (zeroAt_end false parameter)).trans
        (congrArg A.family.fibre (drop_close_at false parameter))
    · have outside : zeroAt ((cubeMap (CubeSub.close true)).apply parameter) ≠ true :=
        fun hit => Bool.noConfusion ((zeroAt_end true parameter).symm.trans hit)
      exact (fibre_other ((cubeMap (CubeSub.close true)).apply parameter) outside).trans
        (congrArg B.family.fibre (drop_close_at true parameter))
  · intro e parameter left right equal
    let compare := endpointCompare (B := B) side
    have movedRight := (raw (B := B)).family.realizedMap_value (cubeMap (CubeSub.close side))
      (congrArg Fibrant.family (raw_endpoint (B := B) side)) ((endpointPresentation iso side).encode.value.apply ⟨parameter, right⟩)
    refine Sigma.ext ?_ ?_
    · exact (congrArg (cubeMap (CubeSub.close side)).apply
        ((endpointPresentation iso side).encode.over ⟨parameter, right⟩)).symm.trans
          (compare.over ((endpointPresentation iso side).encode.value.apply ⟨parameter, right⟩)).symm
    · refine HEq.trans ?_ movedRight.symm
      cases side
      · let hit := zeroAt_end false parameter
        let localMember := cast (fibre_zero (A := A) (B := B)
          ((cubeMap (CubeSub.close false)).apply parameter) hit) left
        have localEq : HEq localMember right := (FibrantIso.cast_heq _ _).trans equal
        let site := ((uaExterior d).apply ((cubeMap (CubeSub.close false)).apply parameter))
        have decoded : (⟨site, localMember⟩ : A.family.total.At e) = ⟨parameter, right⟩ :=
          Sigma.ext (drop_close_at false parameter) localEq
        exact (heq_of_eq (before_decode iso ((cubeMap (CubeSub.close false)).apply parameter) hit left)).trans
          ((FibrantIso.second_heq (FibrantIso.onFibre_total iso.forward site localMember)).trans
            (FibrantIso.second_heq (congrArg iso.forward.value.apply decoded)))
      · have outside : zeroAt ((cubeMap (CubeSub.close true)).apply parameter) ≠ true :=
          fun hit => Bool.noConfusion ((zeroAt_end true parameter).symm.trans hit)
        exact (heq_of_eq (after_decode iso ((cubeMap (CubeSub.close true)).apply parameter) outside left)).trans
          ((FibrantIso.cast_heq _ _).trans equal)
  · exact congrArg (Fibrant.mk endpoint.family) (endpointPresentation_kan iso side)

def path : (pathOfCodes A B).Member (genericCube d) where
  value := code iso
  atLine := rfl
  endpoint side := (code_endpoint iso side).trans ((if side then B else A).classify_generic).symm


private theorem drop_reindex {e : Nat} (sub : CubeSub d e) :
    (cubeMap sub.lift).thenMap (uaExterior d) = (uaExterior e).thenMap (cubeMap sub) :=
  (cubeMap_compose CubeSub.weaken sub.lift).symm.trans
    ((congrArg cubeMap (weaken_lift sub)).trans (cubeMap_compose sub CubeSub.weaken))

/-- If the iso is the literal fibre identification on a named face,
    the interpolation is the constant code there, including composition. -/
theorem code_relative {e : Nat} (sub : CubeSub d e)
    (sameCode : russellUniverse.restrict A sub = russellUniverse.restrict B sub)
    (fixed : ∀ {f : Nat} (site : (representable d).At f) (name : (representable e).At f),
      (cubeMap sub).apply name = site →
      ∀ (before : A.family.fibre site) (after : B.family.fibre site),
        HEq before after → iso.forward.value.apply ⟨site, before⟩ = ⟨site, after⟩) :
    russellUniverse.restrict (code iso) sub.lift = (russellUniverse.restrict B sub).reindex (uaExterior e) := by
  let family := raw (B := B)
  let chart := cubeMap sub.lift
  let candidate := family.reindex chart
  have domains {f : Nat} (parameter : (representable (e+1)).At f) :
      (uaExterior d).apply (chart.apply parameter) =
        (cubeMap sub).apply ((uaExterior e).apply parameter) :=
    congrArg (fun change => change.apply parameter) (drop_reindex sub)
  have compare : russellUniverse.restrict (code iso) sub.lift = candidate := by
    let identity := FamilyMap.Presentation.identity candidate.family.projection
    refine (Fibrant.reindex_equal_of_presentations chart (displayed iso) candidate.family
      (presentation iso) identity family.kan candidate.kan (family.family.reindexFamilyMap chart)
        (family.reindex_preserves chart) ?_ ?_).trans ?_
    · intro f parameter
      let root := chart.apply parameter
      by_cases active : zeroAt root = true
      · let outer := (uaExterior e).apply parameter
        have equalTypes : A.family.fibre ((cubeMap sub).apply outer) =
            B.family.fibre ((cubeMap sub).apply outer) :=
          congrArg (fun (code : RussellCode.{u} e) => code.family.fibre outer) sameCode
        exact (fibre_zero root active).trans ((congrArg A.family.fibre (domains parameter)).trans
          (equalTypes.trans (congrArg B.family.fibre (domains parameter).symm)))
      · exact fibre_other root active
    · intro f parameter before after agree
      let root := chart.apply parameter
      let site := (uaExterior d).apply root
      refine Sigma.ext ?_ ?_
      · rfl
      · by_cases active : zeroAt root = true
        · let member := cast (fibre_zero (A := A) (B := B) root active) before
          have agrees : HEq member after := (FibrantIso.cast_heq _ _).trans agree
          have equal := fixed site ((uaExterior e).apply parameter) (domains parameter).symm member after agrees
          exact (heq_of_eq (before_decode iso root active before)).trans
            ((FibrantIso.second_heq (FibrantIso.onFibre_total iso.forward site member)).trans
              (FibrantIso.second_heq equal))
        · exact (heq_of_eq (after_decode iso root active before)).trans
            ((FibrantIso.cast_heq _ _).trans agree)
    · exact congrArg (Fibrant.mk candidate.family)
        (identity.kan_exact candidate.kan candidate.kan (FamilyMap.identity_preserves candidate.kan))
  exact compare.trans ((B.reindex_compose (uaExterior d) chart).trans
    ((congrArg B.reindex (drop_reindex sub)).trans
      (B.reindex_compose (cubeMap sub) (uaExterior e)).symm))


end Russell.IsoPath

namespace Russell.CompositionInput

variable {d : Nat} (input : CompositionInput.{u} d)

/-- The strict and ordinary presentations of the same raw Glue type are
    joined by a code line constant on every prescribed exterior face. -/
def strictComposePath : (pathOfCodes input.strictComposeCode input.composeCode).Member (genericCube d) :=
  IsoPath.path input.strictComposeIso

theorem strictComposePath_onSide {e : Nat} (sub : CubeSub d e) (active : input.extent.holds sub) :
    russellUniverse.restrict input.strictComposePath.value sub.lift =
      ((input.side.endpoint true).value sub active).reindex (uaExterior e) := by
  have same := (input.strictComposeCode_onSide sub active).trans (input.composeCode_onSide sub active).symm
  refine (IsoPath.code_relative input.strictComposeIso sub same ?_).trans ?_
  · intro f site name onSite before after agree
    have visible : input.glueFace.holds ((cubeMap sub).apply name) := by
      induction name using Quot.ind with
      | mk following => exact input.extent.stable active following
    exact input.strictComposeIso_forward_active site (onSite ▸ visible) before after agree
  · exact congrArg (fun code : RussellCode.{u} e => code.reindex (uaExterior e)) (input.composeCode_onSide sub active)

end Russell.CompositionInput


end NatCubical.Glue.Sections
